import Quasigroup.FinestOrbit
import Quasigroup.FinestStay

/-! Use one transversal for all blocks. In the resulting coordinates, moving an arbitrary vector acts by a return element of a single stabilizer on each entry. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Finest
open Module CyclicScan Subgroup
universe u v w
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime] {I : Type v} [Fintype I]
  {V : Type v} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]
  {U : Type v} [AddCommGroup U] [Module (ZMod p) U] [Nontrivial U]
  (b : V ≃ₗ[ZMod p] (I → U)) (perm : Permutes b (⊤ : Subgroup G))

variable (irr : ¬ Reducible (⊤ : Subgroup G) p V)

def route (irr : ¬ Reducible (⊤ : Subgroup G) p V) (i j : I) :=
  (transitive b perm irr i j).choose

theorem path (i j : I) : action b perm (route b perm irr i j) i = j :=
  (transitive b perm irr i j).choose_spec

def loop (irr : ¬ Reducible (⊤ : Subgroup G) p V) (i : I) (g : G) (j : I) :
    stay b perm i :=
  ⟨(route b perm irr i (action b perm g j))⁻¹ * (g * route b perm irr i j),by
    change action b perm (_ * (_ * _)) i = i
    rw [map_mul,map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,path,map_inv]
    exact Equiv.Perm.inv_eq_iff_eq.mpr (path b perm irr i _).symm⟩

theorem commute (i : I) (g : G) (j : I) :
    route b perm irr i (action b perm g j) * (loop b perm irr i g j).val =
      g * route b perm irr i j :=
  mul_inv_cancel_left _ _

def chart (irr : ¬ Reducible (⊤ : Subgroup G) p V) (i : I) : V ≃ₗ[ZMod p] (I → U) :=
  b.trans (LinearEquiv.piCongrRight
    (fun j => (move b perm (route b perm irr i j) i).symm))

theorem forward (i j : I) (x : V) :
    move b perm (route b perm irr i j) i (chart b perm irr i x j) = b x j :=
  (move b perm (route b perm irr i j) i).apply_symm_apply _

theorem transport (i j : I) (g : G) (x : V) :
    letI := localAction b perm i
    chart b perm irr i (g • x) (action b perm g j) =
      loop b perm irr i g j • chart b perm irr i x j := by
  change _ = move b perm (loop b perm irr i g j).val i _
  apply (move b perm (route b perm irr i (action b perm g j)) i).injective
  have h := move_product b perm (route b perm irr i (action b perm g j))
    (loop b perm irr i g j).val i (chart b perm irr i x j)
  rw [fixed,commute,move_product,path,forward,move_eq] at h
  rw [forward]
  exact h

end QIso.Finest

