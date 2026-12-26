import Supplement.AlternatingGroup.Letters

/-!
# Solvability of the outer group of an alternating group

Every automorphism in the first derived group is induced by a
permutation. A commutator of permutations has positive sign. In all
degrees other than six we may omit the first derived step.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.AltAction
open Equiv Perm Subgroup Finset
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {a b : I}

open Outer Factors
variable {r s : Perm I} {e d : MulAut (alternatingGroup I)}

theorem Via.mul (u : Via r e) (v : Via s d) : Via (r*s) (e*d) := by
  intro x
  rw [MulAut.mul_apply,u,v,mul_inv_rev]
  simp only [mul_assoc]

theorem Via.inv (u : Via r e) : Via r⁻¹ e⁻¹ := by
  intro x
  have h := u (e⁻¹ x)
  rw [MulAut.apply_inv_self] at h
  rw [h,inv_inv,←mul_assoc,←mul_assoc,inv_mul_cancel,one_mul,inv_mul_cancel_right]

theorem Via.commutator (u : Via r e) (v : Via s d) : ⁅e,d⁆ ∈ inners (alternatingGroup I) := by
  have pos : r*s*r⁻¹*s⁻¹ ∈ alternatingGroup I := by
    rw [mem_alternatingGroup,←commutatorElement_def,map_commutatorElement,
      commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)]
  let t : alternatingGroup I := ⟨_,pos⟩
  refine ⟨t,?_⟩
  rw [commutatorElement_def]
  apply MulEquiv.ext
  intro x
  apply Subtype.ext
  exact (((u.mul v).mul u.inv).mul v.inv x).symm

theorem via_outer {k : ℕ} (m : ∀ e ∈ derivedSeries (MulAut (alternatingGroup I)) k,
    ∃ r, Via r e) : derivedSeries (Out (alternatingGroup I)) (k+1) = ⊥ := by
  apply derived_outer
  rw [derivedSeries_succ]
  apply commutator_le.mpr
  intro e he d hd
  obtain ⟨r,u⟩ := m e he
  obtain ⟨s,v⟩ := m d hd
  exact u.commutator v

theorem series (h : 5 ≤ Fintype.card I) :
    derivedSeries (Out (alternatingGroup I)) 2 = ⊥ := by
  obtain ⟨a,b,ab⟩ := edge h
  obtain ⟨i⟩ := third ab h
  refine via_outer (k := 1) fun e m => from_cycles h (fun _ hx => ?_)
  exact image_three h (three ab i) (derived_preserves h (three ab i) e m) hx

theorem series_short (h : 5 ≤ Fintype.card I) (n : Fintype.card I ≠ 6) :
    derivedSeries (Out (alternatingGroup I)) 1 = ⊥ := by
  refine via_outer (k := 0) fun e _ => from_cycles h (fun x hx => ?_)
  exact image_three h hx ((alternatives h e hx).resolve_right fun b => n b.1) hx

theorem solvable (h : 5 ≤ Fintype.card I) : IsSolvable (Out (alternatingGroup I)) := by
  by_cases n : Fintype.card I = 6
  · exact ⟨2,series h⟩
  exact ⟨1,series_short h n⟩

end QIso.Supplement.AltAction
