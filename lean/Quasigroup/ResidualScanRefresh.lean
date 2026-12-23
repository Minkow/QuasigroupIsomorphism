import Quasigroup.ResidualScanCompile

/-! Use the original bases and point enumerations inside the actual generated subgroup. Nothing about the old primitive factors is assumed for the new image. -/
set_option autoImplicit false
namespace QIso.ResidualScan
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
open FlagScan Finest SmallMove PrimeCuts
universe u v
variable {G J : Type u} [Group G] [Group J] {I : Type u}
    (D : I → Input G) (f : J →* G)
set_option synthInstance.maxHeartbeats 145000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 950000

open Isolation QuotientScan
variable {c d z L B M : ℕ} [Finite G] [Fintype I]
set_option maxHeartbeats 1480000

variable (A : ∀ i, Deck (D i).V) (O : Deck I)
    (r : Room c L d z) (law : PrimitiveInput.{u} c)
    (mass : PrimeCuts.volume D ≤ 2^(L*d))
    (P : Parameters c d z L B)
    (distinct : Function.Injective (fun i => (D i).p))
    (old : IsSolvable (start D)) (size : Nat.card G ≤ 2^(B*d^2))
variable {Y : Type v} [MulAction G Y] [DecidableEq Y] [Finite Y] (U : List Y)
    {m : ℕ} (base : Sims.Base (⊤ : Subgroup G) U) (deg : Nat.card Y ≤ m)
variable (H : Subgroup G) (S : List H)

def inclusion (H : Subgroup G) (S : List H) : groupOf S →* G :=
  H.subtype.comp (groupOf S).subtype

omit [Finite G] in
theorem injective : Function.Injective (inclusion H S) :=
  H.subtype_injective.comp (groupOf S).subtype_injective

def refresh : QuotientScan.Result (groupOf S) :=
  QuotientScan.compile (restrict D (inclusion H S)) (decks D (inclusion H S) A)
    (internal S) (internal_all S) O U m d z L r law mass
    (VectorChain.cutBase (VectorChain.cutBase base H) (groupOf S)) deg

include P distinct old size in
theorem fresh :
    Separated (restrict D (inclusion H S)) (refresh D A O r law mass U base deg H S) d z L :=
  compile_ok (restrict D (inclusion H S)) (decks D (inclusion H S) A) O r law mass P
    (primes D _ distinct) (sol D _ (injective H S) old)
    ((degree _ (injective H S)).trans size)
    U (VectorChain.cutBase (VectorChain.cutBase base H) (groupOf S)) deg
    (internal S) (internal_all S)

end QIso.ResidualScan

