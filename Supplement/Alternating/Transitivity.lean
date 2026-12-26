import Supplement.Alternating.SingleLetter

/-!
# Sending two or three specified letters to prescribed targets
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Alternating
open Equiv Finset
universe v
variable {G I : Type v} [Group G] [Fintype I] {σ : G →* Perm I}
  {S : Finset I} {a b c i j k : I}

theorem Cover.two_off (h : Cover σ) (large : 84 ≤ Fintype.card I)
    (n : S.card ≤ 19) (ab : a ≠ b) (ij : i ≠ j)
    (x : a ∉ S) (y : b ∉ S) (u : i ∉ S) (w : j ∉ S) :
    ∃ g, σ g a = i ∧ σ g b = j ∧ ∀ z ∈ S, σ g z = z := by
  obtain ⟨t,e,f⟩ := h.send large (by omega : S.card ≤ 20) x u
  have r : σ t b ∉ insert i S := by
    intro l
    rcases mem_insert.mp l with d|m
    · exact ab ((σ t).injective (e.trans d.symm))
    exact y ((σ t).injective (f _ m) ▸ m)
  obtain ⟨l,p,q⟩ := h.send large
    (by have := card_insert_le i S; omega : (insert i S).card ≤ 20) r
    (show j ∉ insert i S by simp [Ne.symm ij,w])
  refine ⟨l*t,?_,?_,fun z m => ?_⟩
  · rw [map_mul,Perm.mul_apply,e,q i (mem_insert_self _ _)]
  · rw [map_mul,Perm.mul_apply,p]
  rw [map_mul,Perm.mul_apply,f z m,q z (mem_insert_of_mem m)]

theorem Cover.two (h : Cover σ) (large : 84 ≤ Fintype.card I)
    (ab : a ≠ b) (ij : i ≠ j) : ∃ g, σ g a = i ∧ σ g b = j := by
  obtain ⟨t,x,y,_⟩ := h.two_off (S := ∅) large (by simp) ab ij
    (by simp) (by simp) (by simp) (by simp)
  exact ⟨t,x,y⟩

theorem Cover.three (h : Cover σ) (large : 84 ≤ Fintype.card I)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ∃ g, σ g a = i ∧ σ g b = j ∧ σ g c = k := by
  obtain ⟨t,e,f⟩ := h.two large ab ij
  have ne : σ t c ∉ ({i,j} : Finset I) := by
    rw [←e,←f]
    simp [Ne.symm ac,Ne.symm bc]
  obtain ⟨l,p,q⟩ := h.send large
    (by rw [card_eq_two.mpr ⟨_,_,ij,rfl⟩]; omega : ({i,j} : Finset I).card ≤ 20) ne
    (show k ∉ ({i,j} : Finset I) by simp [Ne.symm ik,Ne.symm jk])
  refine ⟨l*t,?_,?_,?_⟩ <;> rw [map_mul,Perm.mul_apply]
  · rw [e,q i (by simp)]
  · rw [f,q j (by simp)]
  exact p

end QIso.Supplement.Alternating
