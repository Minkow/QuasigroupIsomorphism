import Quasigroup.DetectorCharge

/-! One tensor step. Only the final residual group needs to act on the specified columns. No intermediate irreducibility or complete reducibility is assumed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Detector
open Gluing Tensor AxisSteps Moving
universe u v w t i j
variable {G : Type u} [Group G] {H P : Subgroup G} {s : G}
    {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    {X : Type w} [AddCommGroup X] [DistribMulAction H X]
    {A : Type i} [AddCommGroup A] [DistribMulAction H A]
    {R : Section H V X} {D E : AddSubgroup V}
    {p : ℕ} [Fact p.Prime]
attribute [local instance high] both mapsSMul
set_option maxHeartbeats 790000

variable {I : Type j} {J : Type t} {N : I → Space.{u,i} p H} {n : ℕ}

structure Batch (N : I → Space.{u,i} p H) (J : Type t) where
  U : J → Subgroup G
  a : J → G
  mark : ∀ j, Marker p H (U j) (a j)
  axes : ∀ j, Enough N (U j)
  covers : H ≤ iSup U

namespace Batch
variable (B : Batch N J)

def ready (E : AddSubgroup V) := ∀ j, InvariantUnder (B.U j) E

theorem common {x : V} (fixed : ∀ j, ∀ u : B.U j, u • x = x) (h : H) : h • x = x := by
  have l : ⨆ j, B.U j ≤ MulAction.stabilizer G x :=
    iSup_le (fun j u m => fixed j ⟨u,m⟩)
  exact l (B.covers h.property)

theorem reduce [Finite V] [Module (ZMod p) V] (stable : InvariantUnder H E)
    (r : B.ready E) (ind : ∀ j, Strict N n (moved (B.a j) E)) : Bound N n E := by
  rintro Y _ _ sy ⟨L,l⟩
  obtain ⟨D,d⟩ := minimal L sy
  by_cases m : ∃ j, ∃ (u : B.U j) (x : V), x ∈ D ∧ u • x ≠ x
  · obtain ⟨j,e⟩ := m
    exact charge (B.mark j) (d.le.trans l) (r j) d stable (B.axes j) e sy (ind j)
  push Not at m
  exact flat N d sy (fun g x hx => B.common (fun j u => m j u x hx) g)

def precedes (C : Batch N J) :=
  ∀ j k, ∀ u : C.U k, B.a j * u.val = u.val * B.a j

theorem next {C : Batch N J} (r : C.ready E) (h : B.precedes C) (j : J) :
    C.ready (moved (B.a j) E) := fun k => moved_stable (r k) (h j k)
end Batch

end QIso.Detector

