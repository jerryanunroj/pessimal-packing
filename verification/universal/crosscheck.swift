// A separate reader of the geometric certificates in FORMAT.md.
// Compile with swiftc -O (never -Ounchecked). Explicit tests, division
// checks and integer overflow checks are part of the verification.
#if canImport(Darwin)
    import Darwin
#else
    import Glibc
#endif

// The checks are explicit even in a release build. Arithmetic failure
// also stops the executable. Only an exit status of zero is a success.
@inline(__always) func verify(_ ok: Bool, _ message: String = "invalid certificate", line: Int = #line) {
    if !ok {
        fputs("Rejected at source line \(line), \(message)\n", stderr)
        exit(1)
    }
}

typealias Z = Int128
let Q = 1 << 22
let G = 1 << 13
let U = 8 * Q * G
let areaUnit = Z(U) * Z(U)
let scale = Z(1 << 23)
let limit = 128 * scale

func ceiling(_ x: Z, _ y: Z) -> Z {
    verify(x >= 0 && y > 0)
    return (x + y - 1) / y
}

// The input gives a choice at each node but never an endpoint or bound.
final class Source {
    var bytes = [UInt8](repeating: 0, count: 1 << 16)
    var cursor = 0, available = 0
    func byte() -> Int {
        if cursor == available {
            available = bytes.withUnsafeMutableBytes { fread($0.baseAddress, 1, $0.count, stdin) }
            verify(available > 0, "short input")
            cursor = 0
        }
        defer { cursor += 1 }
        return Int(bytes[cursor])
    }
    func word(_ last: Int) -> Int {
        var value = 0
        for j in 0..<4 { value += byte() << (8 * j) }
        verify(value <= last)
        return value
    }
    func index(_ n: Int) -> Int {
        let i = byte()
        verify(i < n)
        return i
    }
    func finish() {
        verify(cursor == available && fgetc(stdin) == EOF && feof(stdin) != 0 && ferror(stdin) == 0)
    }
}

// Interval endpoints are in units of 1/Q. The update order determines
// the implicit split positions in the byte stream.
struct RangeQ {
    var lo: Int, hi: Int
    init(_ l: Int, _ r: Int) {
        lo = l
        hi = r
    }
    func signed(_ sign: Int) -> Self { sign > 0 ? self : Self(-hi, -lo) }
    mutating func intersect(_ l: Int, _ r: Int) -> Bool {
        lo = max(lo, l)
        hi = min(hi, r)
        return lo <= hi
    }
    mutating func atMost(_ sign: Int, _ v: Int) -> Bool {
        if sign > 0 { hi = min(hi, v) } else { lo = max(lo, -v) }
        return lo <= hi
    }
}

struct Box {
    var axes: InlineArray<7, RangeQ>
    init(_ n: Int, _ part: Int) {
        let l = 579 * Q / 400
        func cut(_ k: Int) -> Int { l + (2 * Q - l) * k / 16 }
        let d = n == 12 ? RangeQ(cut(part), cut(part + 1)) : RangeQ(2 * Q, 9 * Q / 4)
        let xy = RangeQ(0, n == 12 ? Q / 2 : 5 * Q / 8)
        let f = n == 12 ? Q / 2 : 0
        let g = n == 12 ? Q - 579 * Q / 800 : 0
        axes = [d, xy, xy, RangeQ(-f, f), RangeQ(-g, g), RangeQ(-f, f), RangeQ(-g, g)]
    }
    // (s+i*x)(r+j*b) <= (Q/2+i*a)(s+j*y), all four factors nonnegative.
    mutating func turns(_ s: RangeQ, _ r: RangeQ, _ x: Int, _ y: Int, _ a: Int, _ b: Int) -> Bool {
        guard axes[b].intersect(-r.hi, r.hi) else { return false }
        for i in [1, -1] {
            for j in [1, -1] {
                let u = max(0, s.lo + axes[x].signed(i).lo)
                let v = max(0, r.lo + axes[b].signed(j).lo)
                let m = Q / 2 + axes[a].signed(i).hi
                let t = s.hi + axes[y].signed(j).hi
                guard m >= 0 && t >= 0 && u * v <= m * t else { return false }
                if u > 0 && !axes[b].atMost(j, (m * t + u - 1) / u - r.lo) { return false }
                if v > 0 && !axes[x].atMost(i, (m * t + v - 1) / v - s.lo) { return false }
                if t > 0 && !axes[a].atMost(-i, Q / 2 - (u * v) / t) { return false }
                if m > 0 && !axes[y].atMost(-j, s.hi - (u * v) / m) { return false }
            }
        }
        return true
    }
    // A negative answer proves that the node needs no cap inequality.
    mutating func budget(_ n: Int) -> Z {
        let d = axes[0]
        let s = RangeQ((d.lo - Q) / 2, (d.hi - Q + 1) / 2)
        let r = RangeQ((2 * Q - d.hi) / 2, (2 * Q - d.lo + 1) / 2)
        for _ in 0..<2 {
            let y0 = axes[2].lo
            guard axes[1].intersect(max(0, y0), s.hi) else { return -1 }
            let x1 = axes[1].hi
            guard axes[2].intersect(0, x1) else { return -1 }
            if n == 12 {
                guard turns(s, r, 1, 2, 3, 4) && turns(s, r, 2, 1, 5, 6) else { return -1 }
            }
        }
        // Complete the square at 44/25 or 19/25 and clip the maximizer.
        let vertex = (n == 12 ? 44 : 19) * Q
        let offset = Z(max(0, 25 * d.lo - vertex, vertex - 25 * d.hi))
        let unit = Z(25 * Q) * Z(25 * Q)
        let excess = Z(vertex) * Z(vertex) + (n == 12 ? -3 : 1) * unit - offset * offset
        return excess < 0 ? -1 : ceiling(scale * excess, unit)
    }
}

// A coordinate is an affine function on the unit cube, in units 1/U.
// All line interpolations are exact, including the half-chord.
struct Axis {
    var c: Int
    var t = InlineArray<7, Int>(repeating: 0)
    init(_ val: Int = 0) { c = val }
    init(_ a: RangeQ, _ j: Int) {
        c = (a.lo + a.hi) * (4 * G)
        t[j] = (a.hi - a.lo) * (4 * G)
    }
    var radius: Int {
        var r = 0
        for j in 0..<7 { r += abs(t[j]) }
        return r
    }
    static func + (_ x: Self, _ y: Self) -> Self {
        var a = Self(x.c + y.c)
        for j in 0..<7 { a.t[j] = x.t[j] + y.t[j] }
        return a
    }
    static prefix func - (_ x: Self) -> Self {
        var a = Self(-x.c)
        for j in 0..<7 { a.t[j] = -x.t[j] }
        return a
    }
    func multiplied(_ p: Int, over q: Int) -> Self {
        func exact(_ x: Int) -> Int {
            verify(x % q == 0)
            return (x / q) * p
        }
        var a = Self(exact(c))
        for j in 0..<7 { a.t[j] = exact(t[j]) }
        return a
    }
}

struct Point {
    var x: Axis, y: Axis
    init(_ a: Axis = Axis(), _ b: Axis = Axis()) {
        x = a
        y = b
    }
    static func + (_ u: Self, _ v: Self) -> Self { Self(u.x + v.x, u.y + v.y) }
    static prefix func - (_ u: Self) -> Self { Self(-u.x, -u.y) }
    static func - (_ u: Self, _ v: Self) -> Self { u + (-v) }
    func half() -> Self { Self(x.multiplied(1, over: 2), y.multiplied(1, over: 2)) }
    func fraction(_ p: Int) -> Self { Self(x.multiplied(p, over: G), y.multiplied(p, over: G)) }
}

// Enclose a determinant by center + linear part + symmetric error.
// Zeros in the linear part use the same seven variables throughout.
struct Form {
    var c: Z = 0
    var t = InlineArray<7, Z>(repeating: 0)
    var err: Z = 0
    var radius: Z {
        var r = err
        for j in 0..<7 { r += abs(t[j]) }
        return r
    }
    var lo: Z { c - radius }
    var hi: Z { c + radius }
    var norm: Z { abs(c) + radius }
    mutating func add(_ b: Self, times k: Z) {
        c += k * b.c
        err += abs(k) * b.err
        for j in 0..<7 { t[j] += k * b.t[j] }
    }
    func times(_ k: Z) -> Self {
        var r = Self()
        r.add(self, times: k)
        return r
    }
}

func wedge(_ a: Point, _ b: Point) -> Form {
    func cross(_ x: Int, _ y: Int, _ u: Int, _ v: Int) -> Z { Z(x) * Z(v) - Z(y) * Z(u) }
    var f = Form()
    f.c = cross(a.x.c, a.y.c, b.x.c, b.y.c)
    for j in 0..<7 {
        f.t[j] = cross(a.x.t[j], a.y.t[j], b.x.c, b.y.c) + cross(a.x.c, a.y.c, b.x.t[j], b.y.t[j])
    }
    f.err = Z(a.x.radius) * Z(b.y.radius) + Z(a.y.radius) * Z(b.x.radius)
    return f
}

struct Polygon {
    let n: Int
    var p = InlineArray<12, Point>(repeating: Point())
    var edge = InlineArray<12, Point>(repeating: Point())
    let twiceD: Form
    init(_ box: Box, _ count: Int) {
        n = count
        func z(_ i: Int) -> Axis { Axis(box.axes[i], i) }
        let d = z(0)
        let x = z(1)
        let y = z(2)
        let a = z(3)
        let b = z(4)
        let c = z(5)
        let h = z(6)
        let one = Axis(U)
        let half = Axis(U / 2)
        let t = d.multiplied(1, over: 2)
        twiceD = wedge(Point(d, Axis()), Point(Axis(), one)).times(2)
        // Table 3. The two trees use different numbering.
        let all: InlineArray<12, Point> = [
            Point(-a, -one + -b), Point(half, -t), Point(x + t, y + -half),
            Point(x + h + one, y + c), Point(x + t, y + half), Point(half, t),
            Point(-a, one + -b), Point(-half, t), Point(x + -t, y + half),
            Point(x + h + -one, y + c), Point(x + -t, y + -half), Point(-half, -t),
        ]
        var i = 0
        for j in 0..<12 where n == 12 || j % 3 != 0 {
            p[i] = all[j]
            i += 1
        }
        verify(i == n)
        for j in 0..<n { edge[j] = p[(j + 1) % n] - p[j] }
    }

}

// Bound a nonnegative ratio N/B in coefficient units. For an outer
// edge in a triple we need the bound only where N >= 0. Equation (56)
// works with any nonnegative integer z, even in that case.
struct Ratio {
    let lower: Z, upper: Z
    init(_ n: Form, _ b: Form, whenPositive: Bool = false) {
        let l = b.lo
        let u = b.hi
        verify(l > 0 && (whenPositive || n.lo >= 0))
        let z = scale * max(0, n.c) / b.c
        var residual = n.times(scale)
        residual.add(b, times: -z)
        let below = ceiling(max(0, -residual.lo), l)
        let above = ceiling(max(0, residual.hi), l)
        lower = max(z - below, scale * max(0, n.lo) / u)
        upper = min(z + above, ceiling(scale * max(0, n.hi), l))
        verify(lower >= 0 && upper >= lower)
    }
}

func solve(_ v: Point, _ l: Point, _ r: Point) -> (Z, Ratio) {
    let den = wedge(l, r)
    let sign: Z = den.c < 0 ? -1 : 1
    let positive = den.times(sign)
    let a = Ratio(wedge(v, r).times(sign), positive).upper
    let b = Ratio(wedge(l, v).times(sign), positive)
    verify(a <= limit && b.upper <= limit)
    return (a, b)
}

struct Total {
    var columns = InlineArray<12, Z>(repeating: 0)
    var gain: Z = 0
    mutating func finishRow(_ weight: Z, _ rhs: Z) {
        verify(abs(rhs) <= limit)
        gain += weight * rhs
    }
    func test(_ n: Int, _ budget: Z) -> Z {
        // Evaluate the weighted inequality separately at each vertex
        // of the simplex {d>=0, sum d<=budget}, including the origin.
        verify(0 <= budget && budget <= scale)
        var margin = scale * gain
        for j in 0..<n { margin = min(margin, scale * gain - budget * columns[j]) }
        verify(margin > 0, "weighted inequality failed")
        return margin
    }
}

extension Polygon {
    func individual(_ i: Int, _ w: Z, _ sum: inout Total) {
        let a = edge[(i + n - 1) % n]
        let b = edge[i]
        let c = edge[(i + 1) % n]
        let den = wedge(a, c).lo
        verify(den > 0)
        let x = max(0, wedge(a, b).hi)
        let y = max(0, wedge(b, c).hi)
        // Both adjacent determinants are nonnegative for a convex
        // polygon. Each order of rounding up gives an upper bound.
        let product = min(ceiling(scale * x, areaUnit) * y, ceiling(scale * y, areaUnit) * x)
        sum.columns[i] -= w * scale
        sum.finishRow(w, -ceiling(product, den))
    }

    // Opposing edge coefficients (51). Accumulate their contribution
    // to the columns and return a bound on the weighted gaps in units
    // scale * U^2. The weights of a triple may switch within the box.
    func stretch(
        _ mode: Int, _ i: Int, _ k: Int, _ a: Int, _ b: Int,
        _ price: Z, _ w: Z, _ sum: inout Total
    ) -> Z {
        let z = -edge[i]
        func gap(_ j: Int) -> Z {
            if j == k || (j + 1) % n == k { return 0 }
            return max(0, wedge(p[j] - p[k], edge[j]).hi)
        }
        func rounded(_ q: Z) -> Z {
            verify(q >= 0 && q <= limit)
            return w * ceiling(price * q, scale)
        }
        if mode == 0 {
            let (l, r) = solve(z, edge[a], edge[b])
            sum.columns[a] += rounded(l)
            sum.columns[b] += rounded(r.upper)
            return l * gap(a) + r.upper * gap(b)
        }
        let j = (b + n - 1) % n
        let h = (b + 1) % n
        let u = edge[j]
        let v = edge[b]
        let t = edge[h]
        let d = wedge(u, v)
        let e = wedge(v, t)
        let switcher = wedge(z, v)
        let l = Ratio(switcher, d, whenPositive: true).upper
        let r = Ratio(switcher.times(-1), e, whenPositive: true).upper
        verify(l <= limit && r <= limit)
        let left = Ratio(wedge(u, z), d).upper
        let right = Ratio(wedge(z, t), e).upper
        var m = max(left, right)
        // Project onto each signed coordinate with positive denominator.
        func project(_ u0: Axis, _ v0: Axis, _ t0: Axis, _ z0: Axis) -> Z {
            let low = Z(v0.c - v0.radius)
            if low <= 0 { return m }
            let extra = max(0, l * Z(u0.radius - u0.c), r * Z(t0.radius - t0.c))
            return ceiling(scale * Z(z0.c + z0.radius) + extra, low)
        }
        m = min(m, project(u.x, v.x, t.x, z.x), project(-u.x, -v.x, -t.x, -z.x))
        m = min(m, project(u.y, v.y, t.y, z.y), project(-u.y, -v.y, -t.y, -z.y))
        sum.columns[j] += rounded(l)
        sum.columns[b] += rounded(m)
        sum.columns[h] += rounded(r)
        return max(l * gap(j), r * gap(h)) + m * gap(b)
    }

    func row(_ from: Source, _ sum: inout Total) -> Bool {
        let mode = from.index(3)
        let i = from.index(n)
        let w = Z(from.word(Int(limit)))
        verify(w > 0)
        if mode == 2 {
            individual(i, w, &sum)
            return true
        }
        let k = from.index(n)
        let pair: InlineArray<4, Int> = [from.index(n), from.index(n), from.index(n), from.index(n)]
        let a = from.index(n)
        let b = from.index(n)
        let x = p[i] + edge[i].fraction(from.word(G)) - p[k]
        let width = wedge(x, edge[i]).lo
        verify(width > 0)
        var loss = twiceD.times(-scale)
        var twiceC: Z = 0
        // Add both half-chord inequalities before taking the radius.
        // The anchors must be on the lines but may be beyond the edges.
        for sign in [1, -1] {
            let j = sign == 1 ? 0 : 2
            let l = pair[j]
            let r = pair[j + 1]
            let start = p[l] + edge[l].fraction(from.word(8 * G) - 4 * G)
            let end = p[r] + edge[r].fraction(from.word(8 * G) - 4 * G)
            let (alpha, beta) = solve(sign > 0 ? -x : x, edge[l], edge[r])
            sum.columns[l] += w * alpha
            sum.columns[r] += w * beta.upper
            let coeff = (beta.lower + beta.upper) / 2
            let remainder = wedge(end - start - x.half(), edge[r])
            loss.add(wedge(x, start), times: Z(sign) * scale)
            loss.add(remainder, times: coeff)
            loss.err += (beta.upper - coeff) * remainder.norm
            let f = wedge(x, edge[r]).lo
            twiceC += min(f * beta.lower, f * beta.upper)
        }
        let price = ceiling(max(0, 2 * scale * twiceD.hi - twiceC), 2 * width)
        verify(price <= limit)
        var rhsLoss = loss.hi
        if price > 0 {
            sum.columns[i] += w * price
            let gaps = stretch(mode, i, k, a, b, price, w, &sum)
            rhsLoss += price * ceiling(gaps, scale)
        }
        verify(rhsLoss < 0, "unprofitable direction")
        let rhs = (-rhsLoss) / areaUnit
        sum.finishRow(w, rhs)
        return false
    }
}

struct Job {
    let input = Source()
    var splits = 0, geometric = 0, weighted = 0, rows = 0, upper = 0
    var depth = 0, longest = 0
    var smallest = Z.max
    mutating func run(_ n: Int, _ part: Int) {
        // Pending siblings, with the lower child processed first.
        var stack = [(Box(n, part), 0)]
        while let entry = stack.popLast() {
            var box = entry.0
            let level = entry.1
            verify(level <= 151)
            depth = max(depth, level)
            let tag = input.byte()
            let budget = box.budget(n)
            if tag == 0 {
                verify(budget < 0, "geometric exclusion failed")
                geometric += 1
            } else if tag <= 7 {
                verify(budget >= 0)
                let j = tag - 1
                let mid = (box.axes[j].lo + box.axes[j].hi) / 2
                verify(box.axes[j].lo < mid && mid < box.axes[j].hi)
                var high = box
                high.axes[j].lo = mid
                box.axes[j].hi = mid
                stack.append((high, level + 1))
                stack.append((box, level + 1))
                splits += 1
            } else {
                verify(tag <= 19 && budget >= 0)
                let polygon = Polygon(box, n)
                var sum = Total()
                for _ in 0..<(tag - 7) {
                    if polygon.row(input, &sum) { upper += 1 }
                    rows += 1
                }
                smallest = min(smallest, sum.test(n, budget))
                weighted += 1
                longest = max(longest, tag - 7)
            }
        }
    }
}

verify(CommandLine.arguments.count == 2)
let part = Int(CommandLine.arguments[1]) ?? -1
verify((0..<16).contains(part))
var job = Job()
job.run(8, part)
job.run(12, part)
job.input.finish()
verify(job.splits + 2 == job.geometric + job.weighted)
print(
    "PASS part=\(part) nodes=\(2*job.splits+2) geometric=\(job.geometric)"
        + " bundles=\(job.weighted) rows=\(job.rows) upper=\(job.upper)"
        + " max_rows=\(job.longest) depth=\(job.depth) min_margin=\(job.smallest)")
