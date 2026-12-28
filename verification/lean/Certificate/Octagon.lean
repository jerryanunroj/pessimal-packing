module

public import Certificate.Tree

@[expose] public section

/- The small eight-point calculation in full. Each hexadecimal literal
encodes one weighted row. The large twelve-point proof uses exactly
the same inductive constructors and reduction test. -/
namespace Pessimal.Cert

def octagon : Tree :=
  (.fork 1
    (.fork 0
      (.fork 1
        (.fork 0
          (.leaf [0x984000008d250000921b0000984000000f800302050400010300453ea00700])
          .empty)
        (.fork 2
          (.fork 0
            (.fork 1
              (.leaf [0x9643000088990000957500009a3d000011020302050400010300479df20700])
              (.leaf [0x8fd20000873900009433000090880000170007060100030507004167aa0200]))
            .empty)
          (.fork 0
            (.fork 1
              (.leaf [0x98400000863e000094650000984000000f80030205040001030041f07c0700])
              (.leaf [0x8f31000089b000009625000096ed00001bed07060100030507003ee8f40200]))
            .empty)))
      .empty)
    (.fork 2
      (.fork 0
        (.fork 2
          (.fork 1
            (.fork 0
              (.leaf [0x90f6000089500000904b0000906f0000168d07060100030507004194cc0200])
              .empty)
            (.leaf [0x921a00008b5d00008bb70000902e000015c107060100030507004029c60200]))
          (.fork 1
            (.fork 0
              (.leaf [0x901700008b30000091f7000096b300001a4e07060100030507003f41210200])
              .empty)
            (.leaf [0x910200008c9d00008d010000965a0000184107060100030507003e00450200])))
        .empty)
      (.fork 0
        (.fork 1
          (.leaf [0x8c100000842f0000903f000092d40000025902010503070002003c7f170600])
          (.leaf [0x9e00000091000000907c000091f8000000000301050300010300343d250700]))
        .empty)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem octagon_checked : Covered true (root true 0) :=
  .direct _ octagon (by decide +kernel)

end Pessimal.Cert
