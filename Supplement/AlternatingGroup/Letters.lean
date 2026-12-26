import Supplement.AlternatingGroup.Edge

/-!
# From the common directed edge to a permutation of letters
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.AltAction
open Equiv Perm Subgroup Finset
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {a b : I}

namespace Family
variable {F : ↥(rest a b) → Perm I} {p q : I} (s : Family F)
include s

theorem ordered (pq : p ≠ q) (along : ∀ i, F i p = q) (i : rest a b) :
    Triangle (F i) p q (F i q) := by
  have t := triangle (s.cycles i) (show F i p ≠ p by rw [along]; exact pq.symm)
  rwa [along] at t

theorem letters (ab : a ≠ b) (pq : p ≠ q) (along : ∀ i, F i p = q) :
    ∃ r : Perm I, r a = p ∧ r b = q ∧ ∀ i : rest a b, r i.val = F i q := by
  let f (x : I) := if m : x ∈ rest a b then F ⟨x,m⟩ q else if x = a then p else q
  have u : f a = p := by simp [f,mem_rest]
  have v : f b = q := by simp [f,mem_rest,ab.symm]
  have l (i : rest a b) : f i.val = F i q := by simp [f,i.property]
  have sur : Function.Surjective f := by
    intro z
    obtain ⟨i,w⟩ := s.moves z
    have t := mem_support.mpr w
    rw [(s.ordered pq along i).support (s.cycles i)] at t
    simp only [mem_insert,mem_singleton] at t
    rcases t with rfl|rfl|rfl
    · exact ⟨a,u⟩
    · exact ⟨b,v⟩
    exact ⟨i,l i⟩
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨sur,rfl⟩),u,v,l⟩

theorem implements (h : 5 ≤ Fintype.card I) (ab : a ≠ b) :
    ∃ r : Perm I, ∀ i, F i = r * (spoke ab i).val * r⁻¹ := by
  obtain ⟨o⟩ := third ab h
  obtain ⟨p,q,pq,w⟩ := s.common h (by rw [Fintype.card_coe, rest_card ab]) o
  obtain ⟨r,u,v,l⟩ := s.letters ab pq w
  refine ⟨r,fun i => ?_⟩
  have t := s.ordered pq w i
  ext z
  obtain ⟨x,rfl⟩ := r.surjective z
  rw [Perm.mul_apply,Perm.inv_apply_self,Perm.mul_apply]
  by_cases xa : x = a
  · rw [xa,u,first ab i,v,w]
  by_cases xb : x = b
  · rw [xb,v,second ab i,l]
  by_cases xi : x = i.val
  · rw [xi,l,last ab i,u,t.back]
  rw [fixed ab i xa xb xi]
  apply t.fixed (s.cycles i)
  · rwa [←u,r.injective.ne_iff]
  · rwa [←v,r.injective.ne_iff]
  rwa [←l i,r.injective.ne_iff]

end Family

def Via (r : Perm I) (e : MulAut (alternatingGroup I)) :=
  ∀ x : alternatingGroup I, (e x).val = r * x.val * r⁻¹

theorem from_cycles (h : 5 ≤ Fintype.card I) {e : MulAut (alternatingGroup I)}
    (m : ∀ x : alternatingGroup I, x.val.IsThreeCycle → (e x).val.IsThreeCycle) :
    ∃ r : Perm I, Via r e := by
  obtain ⟨a,b,ab⟩ := edge h
  obtain ⟨r,t⟩ := (image_family h ab m).implements h ab
  have eq : (alternatingGroup I).subtype.comp e.toMonoidHom =
      (MulAut.conj r).toMonoidHom.comp (alternatingGroup I).subtype := by
    apply MonoidHom.eq_of_eqOn_dense (dense ab)
    rintro _ ⟨i,rfl⟩
    exact t i
  exact ⟨r,fun x => DFunLike.congr_fun eq x⟩

end QIso.Supplement.AltAction
