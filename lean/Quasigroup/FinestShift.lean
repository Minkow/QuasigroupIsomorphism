import Quasigroup.FinestFiltration

/-! The subgroup lowering every term of the displacement filtration by at least r. Products add displacements, and commutators increase the amount lowered. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Finest
open Module CyclicScan Subgroup
universe u v w
variable {G : Type u} [Group G] {V : Type u} [AddCommGroup V] [DistribMulAction G V]
  (H : Subgroup G)
open Separation

def shifts (V : Type u) [AddCommGroup V] [DistribMulAction G V] (r : ℕ) : Subgroup G where
  carrier := {g | g ∈ H ∧ ∀ i, ∀ x ∈ layer H V (i+r), g • x - x ∈ layer H V i}
  one_mem' := ⟨H.one_mem,fun _ _ _ => by simp⟩
  mul_mem' := by
    rintro g h ⟨ag,bg⟩ ⟨ah,bh⟩
    refine ⟨H.mul_mem ag ah,fun i x a => ?_⟩
    have u := add_mem (bg i _ (preserves H h ah a)) (bh i _ a)
    rwa [mul_smul,←sub_add_sub_cancel (g • h • x) (h • x) x]
  inv_mem' := by
    rintro g ⟨ag,bg⟩
    refine ⟨H.inv_mem ag,fun i x a => ?_⟩
    have z := neg_mem (bg i _ (preserves H g⁻¹ (H.inv_mem ag) a))
    rwa [smul_inv_smul,neg_sub] at z

theorem once (V : Type u) [AddCommGroup V] [DistribMulAction G V] : H ≤ shifts H V 1 :=
  fun g h => ⟨h,fun _ _ a => a g h⟩

theorem add_shift (V : Type u) [AddCommGroup V] [DistribMulAction G V] (r s : ℕ) :
    ⁅shifts H V r,shifts H V s⁆ ≤ shifts H V (r+s) := by
  apply commutator_le.mpr
  rintro g ⟨ag,bg⟩ h ⟨ah,bh⟩
  refine ⟨commutator_le_self _ (commutator_mem_commutator ag ah),?_⟩
  intro i v a
  let x := g⁻¹ • (h⁻¹ • v)
  have m : x ∈ layer H V (i+(r+s)) :=
    preserves H _ (H.inv_mem ag) (preserves H _ (H.inv_mem ah) a)
  have e : h • g • x = v := by simp [x]
  have u := bg i _ (bh (i+r) x (by rwa [add_assoc]))
  have t := bh i _ (bg (i+s) x (by rwa [add_assoc,add_comm s r]))
  have w : ⁅g,h⁆ • v - v =
      (g • (h • x - x) - (h • x - x)) - (h • (g • x - x) - (g • x - x)) := by
    have q : ⁅g,h⁆ • v = g • h • x := by
      rw [commutatorElement_def,mul_smul,mul_smul,mul_smul]
    rw [q,smul_sub,smul_sub,e]
    abel
  rw [w]
  exact sub_mem u t

end QIso.Finest

