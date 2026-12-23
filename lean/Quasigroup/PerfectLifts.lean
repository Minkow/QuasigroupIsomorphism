import Quasigroup.PerfectResidue

/-! Two lifts from a perfect group agree if their images agree
modulo a central kernel. Perfectness also makes centrality compose. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Separation
open Subgroup
universe u v w
variable {G : Type u} [Group G] {H K L T : Subgroup G}

namespace Extension
variable {W : Type u} [Group W] {D : Type u} [Group D]
    {π : G →* W} {η : W →* D} {x y : G}

def Central (H : Subgroup G) : Prop := ⁅(⊤ : Subgroup G),H⁆ ≤ ⊥

theorem central_iff : Central H ↔ H ≤ center G := by
  rw [Central,commutator_comm,le_bot_iff,commutator_eq_bot_iff_le_centralizer]
  change H ≤ centralizer Set.univ ↔ _
  rw [centralizer_univ]

theorem same_left (h : Central π.ker) (e : π x = π y) (z : G) : ⁅x,z⁆ = ⁅y,z⁆ := by
  let t := y⁻¹*x
  have m : t ∈ π.ker := by
    rw [MonoidHom.mem_ker,show t = y⁻¹*x from rfl,map_mul,map_inv,e,inv_mul_cancel]
  have c := mem_center_iff.mp (central_iff.mp h m) z
  have k : x = y*t := (mul_inv_cancel_left y x).symm
  rw [k,commutatorElement_def,commutatorElement_def,mul_inv_rev,mul_assoc y t,←c]
  simp only [←mul_assoc,mul_inv_cancel_right]

theorem same_right (h : Central π.ker) (e : π x = π y) (z : G) : ⁅z,x⁆ = ⁅z,y⁆ := by
  rw [←commutatorElement_inv,←commutatorElement_inv y,same_left h e]

theorem unique (q : W →* D) (h : Central q.ker) (pf : Perfect (⊤ : Subgroup G))
    (a b : G →* W) (e : ∀ x, q (a x) = q (b x)) : a = b := by
  have le : ⁅(⊤ : Subgroup G),⊤⁆ ≤ a.eqLocus b := by
    apply commutator_le.mpr
    intro x _ y _
    change a ⁅x,y⁆ = b ⁅x,y⁆
    rw [map_commutatorElement,map_commutatorElement,same_left h (e x),same_right h (e y)]
  exact MonoidHom.ext fun x => le (pf.symm ▸ mem_top x)

theorem twice (pf : Perfect (⊤ : Subgroup G)) (st : ⁅(⊤ : Subgroup G),H⁆ ≤ K)
    (h : Central K) : Central H := by
  have e : ⁅⁅(⊤ : Subgroup G),H⁆,(⊤ : Subgroup G)⁆ ≤ ⊥ := by
    rw [commutator_comm]
    exact (commutator_mono le_rfl st).trans h
  have q := rotate (H := (⊤ : Subgroup G)) e
    (show ⁅⁅H,(⊤ : Subgroup G)⁆,(⊤ : Subgroup G)⁆ ≤ ⊥ by rw [commutator_comm H]; exact e)
  rw [pf] at q
  exact q

theorem composite (pf : Perfect (⊤ : Subgroup G)) (h : Central π.ker)
    (k : Central η.ker) : Central (η.comp π).ker := by
  apply twice pf _ h
  rw [←Subgroup.map_eq_bot_iff,map_commutator]
  refine bot_unique ((commutator_mono le_top ?_).trans k)
  rintro _ ⟨a,m,rfl⟩
  exact m

end Extension
end QIso.Separation
