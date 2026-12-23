import Quasigroup.DetectorFlat

/-! Closure of the degree bound under restriction to a subquotient and under Hom with a specified column. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Detector
open Gluing Tensor AxisSteps
universe u v w t i j
variable {H : Type u} [Group H]
    {V : Type v} [AddCommGroup V] [DistribMulAction H V]
    {X : Type w} [AddCommGroup X] [DistribMulAction H X]
    {W : Type t} [AddCommGroup W] [DistribMulAction H W]
    {R : Section H V X} {D E : AddSubgroup V} {B : AddSubgroup W}
set_option maxHeartbeats 720000

variable {A : Type i} [AddCommGroup A] [DistribMulAction H A] {p : ℕ} [Fact p.Prime]

attribute [local instance high] both mapsSMul
variable {M : AddSubgroup (A →+ V)} {L : Section H (A →+ V) X}

variable {I : Type j} (N : I → Space.{u,i} p H) {n : ℕ}

def Bound (n : ℕ) (E : AddSubgroup V) :=
  ∀ {Y : Type v} [AddCommGroup Y] [DistribMulAction H Y],
    Simple H Y → In H E Y → Degree N n Y

variable {N}

theorem Bound.more (b : Bound N n E) {m : ℕ} (e : n ≤ m) : Bound N m E :=
  fun s h => (b s h).more e

theorem Bound.sub (b : Bound N n E) (l : D ≤ E) : Bound N n D := by
  rintro Y _ _ sx ⟨R,h⟩
  exact b sx ⟨R,h.trans l⟩

theorem Bound.hom [Finite V] (b : Bound N n E) (inv : InvariantUnder H E) (a : I)
    (sx : Simple H X) (h : In H (maps (N a).U E) X) : Degree N (n+1) X := by
  obtain ⟨D,F,i,j,t⟩ := extract inv sx h
  letI := Section.layerAct i j
  obtain ⟨s,l,M,L,d,g,k⟩ := t
  obtain ⟨r,c,⟨U⟩⟩ := b s ⟨Section.layer i j,l⟩
  let T := through (Section.layer i j) U p g k
  exact ⟨a :: r,Nat.succ_le_succ c,⟨T.transfer d⟩⟩

end QIso.Detector

