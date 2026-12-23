import Quasigroup.AffineRecovery
import Mathlib.Algebra.Module.ZMod

/-! Turn a linear solution into an ordered product of powers,
even if the kernel is noncommutative. Only the value of the word
is independent of the ordering. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing.Patch
open Glue
universe u v w r
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M] [DistribMulAction G M]
  {B : Type w} [Group B] (P : Patch G M) {π : G →* B}

namespace Quiet
variable (q : Quiet π M)
variable (p : ℕ) [Fact p.Prime] [Module (ZMod p) M] (S : List π.ker)
  (gen : Short.groupOf S = ⊤)

abbrev entries (i : Fin S.length) := P.error (S.get i).val

include gen in
omit [Fact p.Prime] in
theorem span_values :
    (q.image P).toZModSubmodule p = Submodule.span (ZMod p) (Set.range (entries P S)) := by
  apply le_antisymm
  · rintro _ ⟨g,hg,rfl⟩
    let m := Submodule.span (ZMod p) (Set.range (entries P S))
    have aux (a : π.ker) : P.error a.val ∈ m := by
      have hm : a ∈ Short.groupOf S := by rw [gen]; exact Subgroup.mem_top _
      induction hm using Subgroup.closure_induction with
      | mem x hx =>
        obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
        exact Submodule.subset_span ⟨i,rfl⟩
      | one => rw [Subgroup.coe_one,P.identity]; exact m.zero_mem
      | mul x y _ _ tx ty =>
        rw [Subgroup.coe_mul,q.add P x.property]
        exact m.add_mem tx ty
      | inv x _ tx =>
        rw [Subgroup.coe_inv,q.neg P x.property]
        exact m.neg_mem tx
    exact aux ⟨g,hg⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact ⟨_,(S.get i).property,rfl⟩

include q in
theorem power_value (n : π.ker) (a : ℕ) : P.error (n^a).val = a • P.error n.val := by
  induction a with
  | zero => rw [pow_zero,Subgroup.coe_one,P.identity,zero_smul]
  | succ a ih =>
    rw [pow_succ,Subgroup.coe_mul,q.add P (n^a).property,ih,succ_nsmul]

variable {p}

def word (c : Fin S.length → ZMod p) (l : List (Fin S.length)) : π.ker :=
  (l.map fun i => (S.get i) ^ (c i).val).prod

include q in
theorem word_value (c : Fin S.length → ZMod p) (l : List (Fin S.length)) :
    P.error (word S c l).val = (l.map fun i => c i • entries P S i).sum := by
  induction l with
  | nil => simp [word]
  | cons i l ih =>
    change P.error ((S.get i ^ (c i).val) * word S c l).val = _
    rw [Subgroup.coe_mul,q.add P (S.get i ^ (c i).val).property,q.power_value P,ih,
      ← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_zmod_val,List.map_cons,List.sum_cons]

include q in
theorem evaluate (c : Fin S.length → ZMod p) :
    P.error (word S c Finset.univ.toList).val = ∑ i, c i • entries P S i := by
  rw [q.word_value P,← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]

variable (p)

include gen in
omit [Fact p.Prime] in
theorem coefficients (y : q.image P) :
    ∃ c : Fin S.length → ZMod p, ∑ i, c i • entries P S i = y.val := by
  apply (Submodule.mem_span_range_iff_exists_fun (ZMod p)).mp
  rw [← q.span_values P p S gen]
  exact y.property

def linearSection : q.Section P := fun y =>
  let h := q.coefficients P p S gen y
  ⟨word S h.choose Finset.univ.toList,(q.evaluate P S h.choose).trans h.choose_spec⟩

end Quiet
end QIso.Gluing.Patch
