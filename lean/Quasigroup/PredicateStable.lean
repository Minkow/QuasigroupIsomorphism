import Quasigroup.PredicateRound

/-! The third update supplies exactly the capture premise of the
fixed-prefix density bound. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Catalogue
open Finset Prefix Updates
universe v w
variable {X : Type v} [DecidableEq X] [Fintype X] {A : Finset X}
    {I : Type w} [Fintype I] {C s : ℕ} {J : Catalogue A I}
    {F : Rows X} {z : X} {g : X → X → Finset X} {j : ℕ}

theorem all_tests (hc : 2 ≤ C) (hs : 1 ≤ s) (formats : Fintype.card I ≤ (C*s)^(3*s))
    (arity : ∀ i, J.u i + J.l i ≤ s)
    (one : ∀ S : Finset X, S.card ≤ s →
      Gap A.card C S.card ((J.machine C s z g).next A C s F S).card)
    (two : gapFibres A C s F) (three : J.gaps C F) :
    (J.machine C s z g).tested A C s F :=
  ⟨two,fun S size => ⟨J.count C s F hc hs formats S size,
    cost three (by omega) arity S,one S size⟩⟩

theorem captured (arity : ∀ i, J.u i + J.l i ≤ s)
    (eq : (J.machine C s z g).next A C s ((J.machine C s z g).run A C s j) =
      (J.machine C s z g).run A C s j)
    (i : I) (P : List (↥A)) (param : P.length = J.u i) :
    (stable eq).Captured C (J.u i) (J.l i) P.toFinset (J.check (stable eq).F i P) := by
  let D := stable eq
  intro q k len small a ok
  let d : Index A I := (i,P,q)
  let S := (q.toFinset ∪ P.toFinset).image Subtype.val
  have fit : S.card ≤ s := by
    have h := card_union_le q.toFinset P.toFinset
    have hq := q.toFinset_card_le
    have hp := P.toFinset_card_le
    have h' := arity i
    exact card_image_le.trans (by omega)
  have indexed : J.allowed d S := ⟨param,show q.length < J.l i by omega,rfl⟩
  have ht : J.field C D.F d =
      univ.filter (fun a => live C (J.u i) (J.check D.F i P) k (a::q)) := by
    simp only [field,d,show J.l i - (q.length+1) = k by omega]
  have narrow : J.collect C D.F d S := by
    refine ⟨indexed,?_⟩
    rw [ht]
    rw [live,Fintype.card_coe] at small
    exact lt_of_not_ge small
  have ins : (J.field C D.F d).image Subtype.val ∈ J.extras C s D.F S :=
    mem_image.mpr ⟨d,mem_filter.mpr ⟨source arity indexed,narrow⟩,rfl⟩
  have all := (fixed eq fit).2.2.2.2.2
  apply all
  refine mem_biUnion.mpr ⟨_,ins,mem_image_of_mem _ ?_⟩
  rw [ht]
  exact mem_filter.mpr ⟨mem_univ _,ok⟩

end QIso.Geometry.Catalogue
