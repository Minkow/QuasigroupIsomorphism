import Quasigroup.FanTransport

/-! Elementary circuit facts from the finite rank axioms. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank
open Finset
universe u
variable {X : Type u} [DecidableEq X] {R : Rank X} {S T B C : Finset X} {x y z : X}

theorem free_subset (free : R.r B = B.card) (sub : S ⊆ B) : R.r S = S.card := by
  have eq : S ∪ (B \ S) = B := union_sdiff_of_subset sub
  have h := R.union_bound S (B \ S)
  rw [eq,free,card_sdiff_of_subset sub] at h
  have := card_le_card sub
  exact le_antisymm (R.cap _) (by omega)

theorem no_dependence (free : R.r B = B.card) (sub : S ⊆ B) (inB : x ∈ B)
    (out : x ∉ S) : ¬R.Has S x := by
  rw [Has,free_subset free (insert_subset inB sub),free_subset free sub,card_insert_of_notMem out]
  omega

structure Circuit (R : Rank X) (C : Finset X) : Prop where
  dep : R.r C < C.card
  minimal : ∀ T ⊂ C, R.r T = T.card

theorem Circuit.omit (c : R.Circuit C) (hx : x ∈ C) : R.r (C.erase x) = (C.erase x).card :=
  c.minimal _ (erase_ssubset hx)

theorem Circuit.close (c : R.Circuit C) (hx : x ∈ C) : R.Has (C.erase x) x := by
  have := c.dep
  have := R.mono (erase_subset x C)
  have := c.omit hx
  have := card_erase_add_one hx
  rw [Has,insert_erase hx]
  omega

theorem Circuit.no_proper (c : R.Circuit C) (d : R.Circuit T) (sub : T ⊆ C) :
    T = C := by
  by_contra ne
  exact d.dep.ne (c.minimal _ (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩))

theorem Circuit.not_loop (c : R.Circuit C) (hx : x ∈ C) (len : 1 < C.card) :
    ¬R.Has ∅ x := by
  have s : ({x} : Finset X) ⊂ C := Finset.ssubset_iff_subset_ne.mpr
    ⟨singleton_subset_iff.mpr hx,fun e => by rw [← e,card_singleton] at len; omega⟩
  rw [Has,empty,← show ({x} : Finset X) = insert x ∅ from rfl,c.minimal _ s,card_singleton]
  decide

theorem Circuit.pair (c : R.Circuit C) (hx : x ∈ C) (hy : y ∈ C) (ne : x ≠ y) (len : 2 < C.card) :
    R.Apart ∅ x y := by
  have s : ({y,x} : Finset X) ⊂ C := Finset.ssubset_iff_subset_ne.mpr
    ⟨insert_subset hy (singleton_subset_iff.mpr hx),fun e => by
      rw [← e,card_pair ne.symm] at len; omega⟩
  exact apart_iff.mpr (by simpa [card_pair ne.symm] using c.minimal _ s)

theorem circuit_from (out : x ∉ S) (inside : R.Has S x) :
    ∃ C : Finset X, R.Circuit C ∧ x ∈ C ∧ C ⊆ insert x S := by
  let U := S.powerset.filter fun T => R.Has T x
  obtain ⟨T,ht,minimal⟩ := exists_min_image U card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),inside⟩⟩
  obtain ⟨t,has⟩ := mem_filter.mp ht
  have sub := mem_powerset.mp t
  have miss : x ∉ T := fun e => out (sub e)
  have least (A : Finset X) (le : A ⊆ T) (q : R.Has A x) : T.card ≤ A.card :=
    minimal A (mem_filter.mpr ⟨mem_powerset.mpr (le.trans sub),q⟩)
  obtain ⟨B,b,free,full⟩ := Scene.supporting_basis R T
  have rank : R.r T = T.card := by
    have eq := eq_of_subset_of_card_le b (least B b (has.replace full))
    rwa [← eq]
  refine ⟨insert x T,⟨?_,?_⟩,mem_insert_self _ _,insert_subset_insert _ sub⟩
  · rw [show R.r (insert x T) = R.r T from has,rank,card_insert_of_notMem miss]
    omega
  intro A hA
  have inc := subset_insert_iff.mp hA.1
  by_cases e : x ∈ A
  · have lt := card_lt_card hA
    rw [card_insert_of_notMem miss] at lt
    have away : ¬R.Has (A.erase x) x := by
      intro p
      have := least _ inc p
      have := card_erase_add_one e
      omega
    have step := gain away
    rw [insert_erase e,free_subset rank inc,card_erase_add_one e] at step
    exact step
  rw [erase_eq_of_notMem e] at inc
  exact free_subset rank inc

end QIso.Geometry.Rank
