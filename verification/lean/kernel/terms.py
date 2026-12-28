"""Independent comparison of declarations across Lean export boundaries.

Compare the complete export with closed block exports, the ordinary export
and the implications in steps.ndjson. Structural hashes ignore numeric DAG
indices, bound variable names and elaborator binder hints. They retain
the terms, de Bruijn indices, levels, names (including numeric components),
constant references and argument order. Proof checking is separate.

For a joining implication, compare each domain with the referenced
theorem's type. Substitute that constant for the corresponding bound
variable, then compare the result with the actual closed proof. A
substitution under a binder preserves that binder's own variables.
"""

import json
import re
import time
from array import array
from collections import defaultdict
from functools import lru_cache
from hashlib import sha256


def check(p, detail="unexpected format"):
    if not p:
        raise ValueError(detail)


def H(tag, *fields):
    # All intermediate terms are represented by fixed-size digests.
    return sha256(tag + b"\0" + b"".join(fields)).digest()


def natural(n):
    check(isinstance(n, int) and n >= 0)
    return str(n).encode()


def canonical(d):
    return json.dumps(d, sort_keys=True, separators=(",", ":")).encode()


def block_hashes(table):
    # The order of independent declarations can change at export time.
    # Keep the multiplicity. The name, type and proof are all in the hash.
    return {str(k): [len(v), H(b"proofs", *sorted(v)).hex()] for k, v in table.items()}


def by_owner(table):
    result = []
    for r in table.read_text().splitlines():
        i, _, _, _, n = map(int, r.split())
        result.extend([i] * n)
    return result


pattern_app = re.compile(rb'\{"app":\{"arg":([0-9]+),"fn":([0-9]+)\},"ie":([0-9]+)\}\n')
pattern_nat = re.compile(rb'\{"ie":([0-9]+),"natVal":"([0-9]+)"\}\n')
private = re.compile(r"_private\.Blocks\.B([0-9]+)\.0\.boundaryBox([0-9]+)\.d[0-9]+")
boundary = re.compile(r"boundaryBox([0-9]+)")


class Terms:
    """Read one proof stream.

    Each boundary proof belongs to exactly one block. Compare the
    multiset of declaration digests in each block, retaining individual
    public types for substitution. Other declarations fall into two
    groups. The joining proofs give implications when their references
    to earlier proofs are abstracted. The remaining declarations include
    arithmetic definitions, the geometry and their library dependencies.
    """

    def __init__(self, owner, join_map=None, expected=None):
        self.owner = owner
        self.ref = expected
        self.plan = join_map
        self.keep = join_map is not None
        self.names = [""]
        self.nh = [H(b"root")]
        self.uh = [H(b"zero")]
        # A flat table is important for the complete proof. Only the
        # smaller implication file needs its open terms for substitution.
        self.expr = bytearray()
        self.nr = 0
        self.syntax = []
        self.depth = array("I")
        self.top = {}
        self.small = {}
        self.blocks = defaultdict(list)
        self.joined = set()

    def name(self, d):
        check(len(d) == 2 and d["in"] == len(self.names))
        if "str" in d:
            p = d["str"]["pre"]
            s = d["str"]["str"]
            check(set(d["str"]) == {"str", "pre"} and isinstance(s, str))
            h = H(b"name.str", self.nh[p], s.encode())
        else:
            p = d["num"]["pre"]
            s = str(d["num"]["i"])
            check(set(d["num"]) == {"i", "pre"})
            h = H(b"name.num", self.nh[p], natural(d["num"]["i"]))
        self.nh.append(h)
        self.names.append((self.names[p] + "." if p else "") + s)

    def level(self, d):
        check(len(d) == 2 and d.pop("il") == len(self.uh))
        k, val = next(iter(d.items()))
        if k == "succ":
            v = self.uh[val]
        elif k == "param":
            v = self.nh[val]
        else:
            check(k in ("max", "imax") and len(val) == 2)
            v = self.uh[val[0]] + self.uh[val[1]]
        self.uh.append(H(k.encode(), v))

    def get(self, i):
        if not 0 <= i < self.nr:
            raise ValueError(f"bad expression {i} of {self.nr}")
        return bytes(self.expr[32 * i : 32 * i + 32])

    def node(self, k, v):
        # Return a digest, the syntax required for substitution and the
        # least number of binders needed to close this expression.
        names, lev, dp = self.nh, self.uh, self.depth
        nd = None
        depth = 0
        key = k.encode()
        if k == "const":
            check(set(v) == {"name", "us"})
            r = H(b"const", names[v["name"]], *(lev[u] for u in v["us"]))
        elif k == "sort":
            r = H(key, lev[v])
        elif k == "bvar":
            r = H(key, natural(v))
            nd = (k, v)
            depth = v + 1
        elif k == "strVal":
            r = H(key, v.encode())
        elif k in ("forallE", "lam", "letE"):
            let = k == "letE"
            tags = {"body", "name", "type"} | ({"value", "nondep"} if let else {"binderInfo"})
            check(set(v) == tags and v["name"] < len(names) and (not let or not v["nondep"]))
            ids = (v["type"], v["value"], v["body"]) if let else (v["type"], v["body"])
            r = H(key, *(self.get(i) for i in ids))
            if self.keep:
                nd = (k, *ids)
                depth = max(*(dp[i] for i in ids[:-1]), dp[ids[-1]] - 1)
        elif k == "proj":
            check(set(v) == {"typeName", "idx", "struct"})
            p = names[v["typeName"]] + natural(v["idx"])
            i = v["struct"]
            r = H(key, p, self.get(i))
            if self.keep:
                nd = (k, p, i)
                depth = dp[i]
        else:
            raise ValueError("unsupported expression " + k)
        return r, nd, depth

    def normalize(self, info):
        # Replace indices in a declaration by the data they point to.
        # This includes the constructor and recursor records of each
        # mutual inductive block and the right sides of all its rules.
        record = dict(info)
        for k, v in info.items():
            if k in ("name", "induct", "ctor"):
                record[k] = self.nh[v].hex()
            elif k in ("levelParams", "all", "ctors"):
                record[k] = [self.nh[i].hex() for i in v]
            elif k in ("type", "value", "rhs"):
                record[k] = self.get(v).hex()
            elif k == "rules":
                record[k] = [self.normalize(q) for q in v]
            else:
                check(
                    k
                    in {
                        "cidx",
                        "numFields",
                        "numIndices",
                        "numMinors",
                        "numMotives",
                        "numNested",
                        "numParams",
                        "nfields",
                        "hints",
                        "safety",
                        "kind",
                        "isUnsafe",
                        "isRec",
                        "isReflexive",
                        "k",
                    },
                    k,
                )
        return record

    def reopen(self, key, info):
        # Follow the binders of one implication and reinstate the proofs.
        name, *premises = self.plan[key]
        target = self.ref[name]
        ty, body = info["type"], info["value"]
        check(info["levelParams"] == [] and info["all"] == [info["name"]])
        check(self.depth[ty] == self.depth[body] == 0)
        args = []
        for premise in premises:
            n, typ, _ = self.ref[premise]
            head, dom, ty = self.syntax[ty]
            tag, arg, body = self.syntax[body]
            check(head == "forallE" and tag == "lam", key)
            check(self.get(dom).hex() == self.get(arg).hex() == typ, ("domain", key, premise))
            args.append(H(b"const", bytes.fromhex(n)))

        @lru_cache(None)
        def visit(i, d):
            if self.depth[i] <= d:
                return self.get(i)
            k, *q = self.syntax[i]
            if k == "bvar":
                j = q[0] - d
                check(0 <= j < len(args))
                return args[-1 - j]
            if k == "app":
                return H(b"app", visit(q[0], d), visit(q[1], d))
            if k == "proj":
                return H(b"proj", q[0], visit(q[1], d))
            check(k in ("letE", "lam", "forallE"))
            return H(k.encode(), *(visit(j, d) for j in q[:-1]), visit(q[-1], d + 1))

        check(visit(ty, 0).hex() == target[1], ("conclusion", name))
        check(visit(body, 0).hex() == target[2], ("proof", name))
        visit.cache_clear()
        check(name not in self.joined)
        self.joined.add(name)

    def declaration(self, k, v):
        if k == "inductive":
            check(set(v) == {"types", "ctors", "recs"})
            norm = {tag: [self.normalize(q) for q in group] for tag, group in v.items()}
            first = v["types"][0]["name"]
            label = self.nh[first].hex()
        else:
            check(k in ("def", "thm", "opaque", "axiom", "quot"))
            i = v["name"]
            label = self.nh[i].hex()
            name = self.names[i]
            if k == "thm":
                if self.keep and name in self.plan:
                    self.reopen(name, v)
                    return
                own = private.fullmatch(name)
                pub = boundary.fullmatch(name)
                if (
                    own
                    or pub
                    or name.startswith(("_private.Blocks.R", "closedRange", "Pessimal.Certified."))
                    or name == "Pessimal.Cert.verified"
                ):
                    check(set(v) == {"all", "name", "levelParams", "type", "value"})
                    check(v["all"] == [i] and not v["levelParams"])
                    a, b = self.get(v["type"]), self.get(v["value"])
                    if own or pub:
                        block = self.owner[int(own[2] if own else pub[1])]
                        if own:
                            check(int(own[1]) == block)
                        self.blocks[block].append(H(b"thm", self.nh[i], a, b))
                        if own:
                            return
                    check(name not in self.top, ("duplicate", name))
                    self.top[name] = [label, a.hex(), b.hex()]
                    return
            norm = self.normalize(v)
        rec = H(b"declaration", canonical({k: norm})).hex()
        check(label not in self.small, ("duplicate", label))
        self.small[label] = rec

    def read(self, fp, progress=False):
        raw = sha256()
        meta = next(fp)
        raw.update(meta)
        check("meta" in json.loads(meta))
        expr = self.expr
        app = pattern_app.fullmatch
        nat = pattern_nat.fullmatch
        begin = time.monotonic()
        dp = self.depth
        for line in fp:
            raw.update(line)
            if line.startswith(b'{"app":'):
                m = app(line)
                if not m:
                    raise ValueError("invalid application")
                x, y, i = int(m[2]), int(m[1]), int(m[3])
                if not (x < i and y < i and i == self.nr):
                    raise ValueError("app reference")
                # Avoid Python objects for hundreds of millions of common nodes.
                r = sha256(
                    b"app\0" + expr[32 * x : 32 * x + 32] + expr[32 * y : 32 * y + 32]
                ).digest()
                if self.keep:
                    depth = max(dp[x], dp[y])
                    nd = ("app", x, y) if depth else None
            elif m := nat(line):
                i = int(m[1])
                if self.nr != i:
                    raise ValueError("literal index")
                r = sha256(b"natVal\0" + m[2]).digest()
                if self.keep:
                    depth, nd = 0, None
            else:
                d = json.loads(line)
                if "in" in d:
                    self.name(d)
                    continue
                if "il" in d:
                    self.level(d)
                    continue
                if "ie" not in d:
                    check(len(d) == 1)
                    self.declaration(*next(iter(d.items())))
                    continue
                check(len(d) == 2 and d.pop("ie") == self.nr, "expression index")
                r, nd, depth = self.node(*next(iter(d.items())))
            expr.extend(r)
            if self.keep:
                dp.append(depth)
                self.syntax.append(nd)
            self.nr += 1
            if progress and self.nr % 10000000 == 0:
                print(
                    self.nr,
                    "nodes,",
                    len(self.top),
                    "pieces and joins in",
                    round(time.monotonic() - begin, 1),
                    "s",
                    flush=True,
                )
        if self.keep:
            check(len(self.joined) == len(self.plan))
        return {
            "raw": raw.hexdigest(),
            "blocks": block_hashes(self.blocks),
            "top": self.top,
            "common": self.small,
            "expressions": self.nr,
            "joined": len(self.joined),
        }


def match_common(table, other):
    for name, h in other.items():
        if name in table:
            check(table[name] == h, ("definition mismatch", name))
        else:
            table[name] = h


def mapping(path):
    rows = [s.split() for s in path.read_text().splitlines()]
    result = {r[0]: r[1:] for r in rows}
    check(len(rows) == len(result))
    return result


def compare_closed(whole, parts, ordinary, steps, plan):
    common = dict(ordinary["common"])
    check(not ordinary["blocks"] and not ordinary["top"])
    blocks = {}
    top = {}
    for r in parts:
        match_common(common, r["common"])
        check(not set(blocks).intersection(r["blocks"]))
        blocks.update(r["blocks"])
        check(not set(top).intersection(r["top"]))
        top.update(r["top"])
    check(blocks == whole["blocks"], "different block proofs")
    for k, v in top.items():
        check(whole["top"][k] == v, ("piece", k))
    joins = {v[0] for v in plan.values()}
    check(not joins.intersection(top) and set(whole["top"]) == joins | set(top))
    check(len(joins) == steps["joined"] == len(plan) and not steps["blocks"] and not steps["top"])
    match_common(common, steps["common"])
    for k, v in whole["common"].items():
        check(common.get(k) == v, ("missing or different global declaration", k))
    print("Matched declarations in the closed export with the component exports.")
    print(
        "Global records",
        len(whole["common"]),
        "Proof declarations in blocks",
        sum(v[0] for v in blocks.values()),
        "Pieces",
        len(top),
        "Joining implications",
        len(joins),
    )
    print("Uncompressed proof digest", whole["raw"])
    print("Reinstated every premise and matched every conclusion and proof.")
