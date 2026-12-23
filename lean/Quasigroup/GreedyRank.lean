import Quasigroup.ClosureRank

/-! The stabilization rule uses the *maximum over orders* of a list of
fresh entries. Below the truncation every order gives the same test. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Geometry.ShortClosure
open Finset
universe u
variable {A : Type u} [DecidableEq A] {n : ℕ}
    (C : ShortClosure A n) {S : Finset A} {L V : List A}

/-- Read from the tail, so the next extension is a cons. -/
def Fresh (C : ShortClosure A n) (S : Finset A) : List A → Prop
  | [] => True
  | x::L => Fresh C S L ∧ x ∉ C.cl (L.toFinset ∪ S)

theorem fresh_iff (size : L.length + S.card ≤ n) :
    C.Fresh S L ↔ C.rank.Adds S L := by
  induction L with
  | nil => simp [Fresh]
  | cons a L ih =>
    have small : (L.toFinset ∪ S).card < n := by
      have := card_union_le L.toFinset S
      have := L.toFinset_card_le
      rw [List.length_cons] at size
      omega
    rw [Fresh,Rank.adds_cons,C.rank_has small,ih (by rw [List.length_cons] at size; omega)]

theorem any_order (size : L.length + S.card ≤ n) (e : L.Perm V) :
    C.Fresh S L ↔ C.Fresh S V := by
  rw [C.fresh_iff size,C.fresh_iff (by rwa [← e.length_eq])]
  exact ⟨fun h => h.perm e,fun h => h.perm e.symm⟩

theorem rank_max (S : Finset A) :
    IsGreatest {k | ∃ L : List A, L.toFinset ⊆ S ∧ L.length = k ∧ k ≤ n ∧ C.Fresh ∅ L}
      (C.rank.r S) := by
  constructor
  · obtain ⟨B,bs,bi,e⟩ := C.family.basis S
    have val : B.card = C.rank.r S := e
    have h := C.trunc S
    refine ⟨B.toList,by simpa using bs,by simpa using val,h,?_⟩
    rw [C.fresh_iff (by simpa [val] using h)]
    have full : C.rank.r B = B.card := C.free_rank.mp bi
    simp [Rank.Adds,full]
  · rintro k ⟨L,sub,rfl,cap,good⟩
    rw [C.fresh_iff (by simpa using cap),Rank.Adds] at good
    simp only [union_empty,Rank.empty,add_zero] at good
    exact good.symm.le.trans (C.rank.mono sub)

end QIso.Geometry.ShortClosure
