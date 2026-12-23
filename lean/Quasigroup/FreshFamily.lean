import Quasigroup.PointCode

/-! One shared contraction for the whole labelled set. It is independent
over every old support and every old auxiliary list together. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank
open Finset Code
universe u
variable {X : Type u} [DecidableEq X] {R : Rank X} {h r K M : ℕ}
    {I J : Finset (R.Code h r)} {E : Finset X} {V W : List X} {f : R.Code h r → X}

/-- Conditions inherited unchanged by restriction to any subset. -/
structure Realizes {R : Rank X} {h r : ℕ}
    (I : Finset (R.Code h r)) (V : List X) (f : R.Code h r → X) : Prop where
  fresh : R.Adds (data I) V
  support : ∀ c ∈ I, R.Has (c.P ∪ V.toFinset) (f c)
  link : ∀ c ∈ I, R.Link (c.U.toFinset ∪ V.toFinset) c.pt (f c)

theorem Realizes.restrict (F : Realizes I V f) (le : J ⊆ I) : Realizes J V f :=
  ⟨F.fresh.weaken (subdata le),fun c hc => F.support c (le hc),fun c hc => F.link c (le hc)⟩

theorem Realizes.spans (F : Realizes I V f) :
    R.Spans (V.toFinset ∪ base I) (I.image f) := by
  intro x hx
  obtain ⟨c,ci,rfl⟩ := mem_image.mp hx
  rw [union_comm]
  exact (F.support c ci).up (union_subset_union (uses ci) (Subset.refl _))

variable [Fintype X]

theorem Rich.realize (H : R.Rich h K M) (inc : data I ⊆ E)
    (fit : slots h r + reserve h r ≤ K)
    (cap : E.card + I.card * slots h r + reserve h r ≤ M) :
    ∃ (V : List X) (f : R.Code h r → X), V.length ≤ I.card * slots h r ∧
      R.Adds E V ∧ Realizes I V f := by
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨[],Code.pt,Nat.zero_le _,adds_nil _ _,adds_nil _ _,?_,?_⟩ <;> simp
  | @insert c I ci ih =>
    rw [card_insert_of_notMem ci,add_mul,one_mul] at cap ⊢
    obtain ⟨V,f,n,g,F⟩ := ih ((subdata (subset_insert _ _)).trans inc) (by omega)
    have cost : (V.toFinset ∪ E).card + reserve h r ≤ M := by
      have := card_union_le V.toFinset E
      have := V.toFinset_card_le
      omega
    have pre := (requires (mem_insert_self c I)).trans inc
    obtain ⟨W,w,len,free,span,link⟩ := H.replace c (pre.trans subset_union_right) fit cost
    have add := g.merge free
    refine ⟨W ++ V,Function.update f c w,by rw [List.length_append]; omega,add,add.weaken inc,?_,?_⟩
    · intro d hd
      rw [List.toFinset_append]
      rcases mem_insert.mp hd with rfl|di
      · rw [Function.update_self]
        exact span.up (union_subset_union (Subset.refl _) subset_union_left)
      · rw [Function.update_of_ne (show d ≠ c from fun e => ci (e ▸ di))]
        exact (F.support d di).up (union_subset_union (Subset.refl _) subset_union_right)
    · intro d hd
      rw [List.toFinset_append]
      rcases mem_insert.mp hd with rfl|di
      · rw [Function.update_self]
        exact link.up (union_subset_union (Subset.refl _) subset_union_left)
      · rw [Function.update_of_ne (show d ≠ c from fun e => ci (e ▸ di))]
        exact (F.link d di).up (union_subset_union (Subset.refl _) subset_union_right)

end QIso.Geometry.Rank
