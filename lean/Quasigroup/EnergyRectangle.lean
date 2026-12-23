import Quasigroup.EnergyTriples
import Quasigroup.EnergyEliminate

/-! Every fixed nonzero coefficient array is controlled by the energy of the partial graph. Undefined cells occur only inside a failed event. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Energy
open Finset Fourier
universe u v w t
variable {A : Type u} [AddCommGroup A] [Fintype A] {B : Type v} [AddCommGroup B]
  {I : Type w} [Fintype I] [DecidableEq I]
variable {K : Type t} [Field K] [Module K B]
  (f : A → B) (P : A → Prop)

variable (a : I × I → K)

def test (W : Board I A) (i : I × I) (x y : A) :=
  holdsAt f P a (refill W i x y)

omit [Fintype A] in
theorem marked (W : Board I A) (i : I × I) {x y : A}
    (h : test f P a W i x y) : P (x+y) := by
  have w := h.2.1 i.1 i.2
  simpa only [atCell,refill,Function.update_self] using w

omit [Fintype A] in
theorem four (W : Board I A) (i : I × I) (z : a i ≠ 0) (x x' y y' : A) :
    tag (test f P a W i x y) * tag (test f P a W i x' y) *
      (tag (test f P a W i x y') * tag (test f P a W i x' y')) ≤
      tag (para f P (x+y,x'+y,x+y')) := by
  simp only [joint]
  apply mono
  rintro ⟨⟨r,s⟩,u,v⟩
  have e := cancel f W i z r.2.2 v.2.2 s.2.2 u.2.2
  have q : x'+y+(x+y')-(x+y) = x'+y' := by abel
  dsimp only [para]
  rw [q]
  exact ⟨marked f P a W i r,marked f P a W i s,marked f P a W i u,marked f P a W i v,e⟩

theorem prob : density (holdsAt f P a) ^ 4 ≤ density (para f P) := by
  by_cases h : a = 0
  · have e : density (holdsAt f P a) = 0 := by simp [density,holdsAt,h]
    rw [e,zero_pow (by decide : 4 ≠ 0)]
    exact mass _
  obtain ⟨i,z⟩ : ∃ i, a i ≠ 0 := by
    by_contra! w
    exact h (funext w)
  let F (W : Board I A) := tag (holdsAt f P a W)
  change mean F ^ 4 ≤ _
  rw [resample_cell i F]
  apply (mean_pow (fun _ => mean_nonneg fun _ => mean_nonneg fun _ => pos _) 4).trans
  apply mean_bound
  intro W
  refine (rectangle (fun x y => tag (test f P a W i x y))).trans ?_
  refine le_trans ?_ (corners (fun t => tag (para f P t))).le
  exact mean_le fun x => mean_le fun x' => mean_le fun y => mean_le fun y' => four f P a W i z x x' y y'

end QIso.Energy

