import Quasigroup.MaskInfo
import Quasigroup.UniformLaw
import Mathlib.Algebra.Module.ZMod

/-! Decoding the digit masks and proving exact uniformity in the
generated subgroup. Coefficients are uniform modulo P, which need
not be a power of two. Their individual bits need not be independent. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
open Finset
namespace QIso.Entropy
open Law

variable {I G : Type*} [Fintype I] [AddCommGroup G]

theorem digits (L m : ℕ) (hm : m < 2^L) :
    (∑ i : Fin L, 2^i.val * (if m.testBit i.val then 1 else 0 : ℕ)) = m := by
  induction L generalizing m with
  | zero =>
    have h : m = 0 := by simpa using hm
    simp [h]
  | succ L ih =>
    rw [Fin.sum_univ_succ]
    have h : m/2 < 2^L := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      (by rwa [pow_succ] at hm)
    simp only [Fin.val_zero,Fin.val_succ,Nat.testBit_zero,Nat.testBit_succ,
      pow_zero,one_mul,pow_succ',mul_assoc,← mul_sum,ih _ h]
    split <;> rename_i ht <;> simp at ht <;> omega

theorem digits_smul (L m : ℕ) (hm : m < 2^L) (x : G) :
    (∑ i : Fin L, (2^i.val:ℕ) • (if m.testBit i.val then x else 0)) = m • x := by
  have h := congrArg (fun a : ℕ => a • x) (digits L m hm)
  simpa [sum_smul,mul_smul,ite_smul] using h

theorem decode (L : ℕ) (m : I → ℕ) (hm : ∀ j, m j < 2^(L+1)) (x : G) (D : I → G) :
    digitMap (L+1) (fun i => (if i = 0 then x else 0) +
      ∑ j, if (m j).testBit i.val then D j else 0) =
      x + ∑ j, m j • D j := by
  change (∑ i : Fin (L+1), (2^i.val:ℕ) • ((if i = 0 then x else 0) +
    ∑ j, if (m j).testBit i.val then D j else 0)) = _
  simp only [smul_add,smul_sum,sum_add_distrib]
  rw [sum_comm]
  simp only [smul_ite,smul_zero,Fintype.sum_ite_eq',Fin.val_zero,pow_zero,one_smul]
  congr 1
  exact sum_congr rfl fun j _ => by simpa [smul_ite] using digits_smul (L+1) _ (hm j) (D j)

def generated (D : I → G) := AddSubgroup.closure (Set.range D)

variable {P : ℕ} [NeZero P]

theorem val_action (hP : ∀ x : G, P • x = 0) (c : ZMod P) (x : G) :
    letI := AddCommGroup.zmodModule hP
    c.val • x = c • x := by
  letI := AddCommGroup.zmodModule hP
  change c.val • x = c • x
  rw [← Nat.cast_smul_eq_nsmul (ZMod P), ZMod.natCast_zmod_val]

def combine (hP : ∀ x : G, P • x = 0) (D : I → G) : (I → ZMod P) →+ G where
  toFun c := ∑ i, (c i).val • D i
  map_zero' := by simp
  map_add' c d := by
    letI := AddCommGroup.zmodModule hP
    simp only [Pi.add_apply, val_action hP,add_smul,sum_add_distrib]

theorem combine_range (hP : ∀ x : G, P • x = 0) (D : I → G) :
    (combine hP D).range = generated D := by
  have hd (i : I) : D i ∈ generated D := AddSubgroup.subset_closure (Set.mem_range_self i)
  apply le_antisymm
  · rintro _ ⟨c,rfl⟩
    exact (generated D).sum_mem fun i _ => (generated D).nsmul_mem (hd i) _
  · rw [generated, AddSubgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    letI := AddCommGroup.zmodModule hP
    refine ⟨fun j => if j = i then 1 else 0, ?_⟩
    change (∑ j, (if j = i then (1 : ZMod P) else 0).val • D j) = D i
    simp [val_action hP,ite_smul]

namespace Prob
variable [Fintype G]

def flat (H : AddSubgroup G) := ofVar (uniform H) (fun x : H => x.val)

theorem onto_group {A : Type*} [AddCommGroup A] [Fintype A]
    (f : A →+ G) (H : AddSubgroup G) (hf : f.range = H) :
    ofVar (uniform A) f = flat H := by
  let g : A →+ H := f.codRestrict H (fun x => hf ▸ (show f x ∈ f.range from ⟨x,rfl⟩))
  have hg : Function.Surjective g := by
    rintro ⟨x,hx⟩
    rw [← hf] at hx
    obtain ⟨a,ha⟩ := hx
    exact ⟨a,Subtype.ext ha⟩
  apply of_eq.mpr
  exact (uniform_image g hg).map Subtype.val

theorem coeffs [DecidableEq I] (hP : ∀ x : G, P • x = 0) (D : I → G) :
    ofVar (uniform (I → ZMod P)) (fun c => ∑ i, (c i).val • D i) = flat (generated D) :=
  onto_group (combine hP D) _ (combine_range hP D)

end Prob
end QIso.Entropy
