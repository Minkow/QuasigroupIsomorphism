import Quasigroup.CoupledLabels
import Quasigroup.TourScans

/-! On one orbit the first coordinate is determined by its value
on the chosen point. Its kernel acts by the second coordinate
alone on that orbit. -/
set_option autoImplicit false
namespace QIso.Coupled
open Short Schreier Glue
universe u v w z r t
variable {G : Type u} [Group G] {F : Type v} [Group F] {C : Type w} [Group C]
  {Y : Type z} [MulAction G Y] [MulAction F Y] [MulAction C Y]
  {A : Type r}

namespace Data
variable (d : Data G F C Y)

variable (x : d.Label)

def fixes := (stabilizes (G := F) (d.root x)).comap d.left

def Fiber := {y : Y // d.label y = x}

instance [Finite Y] : Finite (d.Fiber x) := inferInstanceAs (Finite (Subtype _))

theorem kernel_on_fiber {g : G} (m : g ∈ d.fixes x) {y : Y} (h : d.label y = x) :
    g • y = d.right g • y := by
  obtain ⟨a,rfl⟩ := (d.fiber x y).mp h
  have p : d.left g • d.root x = d.root x := m
  rw [d.effect,d.comm,d.comm (d.left g) a,p]

variable {S : List G} (stable : ∀ g ∈ groupOf S, g • x = x)
include stable

theorem small [Finite Y] : Small (groupOf S) (d.fixes x) (Nat.card (d.Fiber x)) := by
  classical
  have in_fiber (g : G) (m : g ∈ groupOf S) : d.label (d.left g • d.root x) = x :=
    (d.factored g x).symm.trans (stable _ m)
  let κ (g : G) : d.Fiber x :=
    if h : g ∈ groupOf S then ⟨_,in_fiber g h⟩ else ⟨_,d.label_root x⟩
  refine by_values κ le_rfl ?_
  intro g m t n e
  simp only [κ,dif_pos m,dif_pos n] at e
  have a : d.left g • d.root x = d.left t • d.root x := congrArg Subtype.val e
  change d.left (t⁻¹*g) • d.root x = d.root x
  rw [map_mul,map_inv,mul_smul,a,inv_smul_smul]

theorem cap [Fintype Y] : Small (groupOf S) (d.fixes x) (Fintype.card Y) := by
  have h : Nat.card (d.Fiber x) ≤ Nat.card Y :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  rw [Nat.card_eq_fintype_card (α := Y)] at h
  exact fun _ m e => (d.small x stable _ m e).trans h

omit stable
variable [DecidableEq Y] [Fintype Y]

def test (g : G) := decide (d.left g • d.root x = d.root x)

omit [Fintype Y] in
theorem test_iff (g : G) : d.test x g = true ↔ g ∈ d.fixes x := decide_eq_true_iff

def reps (S : List G) := tour (d.test x) S (Fintype.card Y)

def ker (S : List G) := raw (d.test x) S (d.reps x S)

include stable

theorem tour_complete :
    Frame S (d.fixes x) (d.reps x S) ∧ next (d.test x) S (d.reps x S) = none :=
  closed (d.test_iff x) (d.cap x stable)

theorem kernel : groupOf (d.ker x S) = groupOf S ⊓ d.fixes x :=
  cut (d.test_iff x) (d.tour_complete x stable).1 (d.tour_complete x stable).2

theorem branches : (d.reps x S).length ≤ Nat.card (d.Fiber x) :=
  d.small x stable _ (d.tour_complete x stable).1.inside (d.tour_complete x stable).1.unique

theorem price :
    scans (d.test x) S (Fintype.card Y) [1] ≤ Nat.card (d.Fiber x) ∧
    (d.ker x S).length ≤ 2*S.length*Nat.card (d.Fiber x) := by
  refine ⟨checks_le (d.test_iff x) (d.cap x stable) (d.small x stable),?_⟩
  rw [ker,raw_count]
  exact Nat.mul_le_mul_left _ (d.branches x stable)

end Data
end QIso.Coupled
