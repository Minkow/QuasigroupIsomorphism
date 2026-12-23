import Quasigroup.CyclicFieldModel

/-! For any chosen minimal vector the submodule, scalar action, cardinality, rank and generator supplied by the computation match the reference chart. -/
set_option autoImplicit false
namespace QIso.CyclicField
open CyclicScan Short Module
universe u v w
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    [DecidableEq X] [Fintype X] (S : List G) {x y : X}
set_option maxHeartbeats 540000

variable {K : Type w} [Field K] {Y : Type v} [AddCommGroup Y] [Module K Y]

open FlagScan

variable (A : Deck X) (gen : groupOf S = ⊤)

theorem package (m : Minimal S x) :
    letI := move S gen x
    ∀ B : Chart G (primary S x) Y K, Nonempty (Data.Model (atPoint S gen A x) Y K B.ρ) := by
  letI := move S gen x
  intro B
  let C := listOf S A x
  letI := C.present
  letI := C.dec
  let a := point S x
  have nz : a ≠ 0 := point_ne S m
  have c := spans S gen m a nz
  let u : K →+ primary S x := AddMonoidHom.mk' (B.key a) (B.sum a)
  simp only [atPoint,scan_eq]
  exact ⟨{
    e := B.e
    code := u
    injective := B.injective a nz
    one := B.unit a
    all := fun _ => B.range S a C.entries C.all gen c
    equivariant := B.maps
    decode := fun k => B.apply k a
    acts := B.action S a C.entries C.all gen c
    count := B.count S a C.entries C.all gen c nz C.once
    rank := B.rank S a C.entries C.all gen c nz C.once }⟩
end QIso.CyclicField

