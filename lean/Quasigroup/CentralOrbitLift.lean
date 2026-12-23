import Quasigroup.MarkerOrbitPart
import Quasigroup.CentralSylow

/-! The orbit equation rewrites each seed as a commutator. A central error therefore disappears after a single application of this word. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CentralOrbit
open Moving Subgroup Separation Separation.Extension
universe u v w
variable {G : Type u} [Group G] {W : Type u} [Group W]
    {π : G →* W} {x y s t : G} {H P : Subgroup W}
    {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 770000

def rectify (s x : G) := ⁅s*x*s⁻¹,s⁆

theorem exact_word : OrbitLaw s x ↔ x = rectify s x := by
  have id : rectify s x = s*x*s*(s*s*x)⁻¹ := by
    unfold rectify
    rw [commutatorElement_def]
    group
  rw [id,eq_mul_inv_iff_mul_eq,OrbitLaw,mul_assoc x (s*s)]

theorem fixed (z : Central π.ker) (e : π x = π y) : rectify s x = rectify s y := by
  apply same_left z
  simp only [map_mul,map_inv,e]

theorem projects (π : G →* W) (s x : G) :
    π (rectify s x) = rectify (π s) (π x) := by
  simp only [rectify,map_commutatorElement,map_mul,map_inv]

theorem lift (z : Central π.ker) (m : OrbitLaw (π s) (π x)) :
    π (rectify s x) = π x ∧ OrbitLaw s (rectify s x) := by
  have e := (projects π s x).trans (exact_word.mp m).symm
  exact ⟨e,exact_word.mpr (fixed z e.symm)⟩

theorem unique_seed (z : Central π.ker) (e : π x = π y)
    (hx : OrbitLaw s x) (hy : OrbitLaw s y) : x = y :=
  (exact_word.mp hx).trans ((fixed z e).trans (exact_word.mp hy).symm)

end QIso.CentralOrbit

