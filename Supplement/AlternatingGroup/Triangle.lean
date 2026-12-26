import Supplement.AlternatingGroup.Stars

/-!
# The oriented triangle of a three-cycle
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.AltAction
open Equiv Perm Subgroup Finset
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {a b : I}

variable {f g : Perm I} {z p q : I}

structure Triangle (f : Perm I) (z p q : I) : Prop where
  zp : z ≠ p
  pq : p ≠ q
  qz : q ≠ z
  out : f z = p
  edge : f p = q
  back : f q = z

theorem triangle (h : f.IsThreeCycle) (m : f z ≠ z) : Triangle f z (f z) (f (f z)) := by
  have back : f (f (f z)) = z := by
    have t := pow_orderOf_eq_one f
    rw [h.orderOf,show (3:ℕ) = 1+1+1 by rfl,pow_succ',pow_succ',pow_one] at t
    exact DFunLike.congr_fun t z
  have v : f z ≠ f (f z) := fun t => m (f.injective t).symm
  refine ⟨m.symm,v,?_,rfl,rfl,back⟩
  intro t
  rw [t] at back
  exact m back

theorem Triangle.support (t : Triangle f z p q) (h : f.IsThreeCycle) :
    f.support = {z,p,q} := by
  have c : ({z,p,q} : Finset I).card = 3 := card_eq_three.mpr ⟨z,p,q,t.zp,t.qz.symm,t.pq,rfl⟩
  symm
  apply eq_of_subset_of_card_le _ (h.card_support.le.trans c.ge)
  simp only [insert_subset_iff,singleton_subset_iff,mem_support,t.out,t.edge,t.back]
  exact ⟨t.zp.symm,t.pq.symm,t.qz.symm⟩

theorem Triangle.fixed (t : Triangle f z p q) (h : f.IsThreeCycle)
    {w : I} (wz : w ≠ z) (wp : w ≠ p) (wq : w ≠ q) : f w = w := by
  rw [←notMem_support,t.support h]
  simp [wz,wp,wq]

omit [Fintype I] [DecidableEq I] in
theorem Triangle.shared (t : Triangle g z p q) (h : (f*g)^2 = 1) (m : f z = z) :
    f p = q := by
  apply g.injective
  apply f.injective
  rw [t.back,←t.out]
  rw [sq] at h
  exact (congrArg (fun u : Perm I => u z) h).trans m.symm

end QIso.Supplement.AltAction
