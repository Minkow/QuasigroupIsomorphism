import Quasigroup.FreshFamily

/-! Consistency when the first and third families are jointly fresh.
Removing an old auxiliary list is done separately for each code. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank
open Finset Code
universe u
variable {X : Type u} [DecidableEq X] {R : Rank X} {h r : ℕ}
    {I J : Finset (R.Code h r)} {S E : Finset X} {V W : List X} {f g : R.Code h r → X}

theorem Realizes.common (F : Realizes I V f) (G : Realizes I W g)
    (both : R.Adds (data I) (V ++ W)) (c : R.Code h r) (ci : c ∈ I) :
    R.Link (V.toFinset ∪ W.toFinset) (f c) (g c) := by
  have joint := both.weaken (requires ci)
  rw [union_comm] at joint
  have old := (c.fresh.merge joint).before
  rw [List.toFinset_append,union_comm] at old
  have left := (F.link c ci).up (union_subset_union (Subset.refl _)
    (show V.toFinset ⊆ V.toFinset ∪ W.toFinset from subset_union_left))
  have right := (G.link c ci).up (union_subset_union (Subset.refl _)
    (show W.toFinset ⊆ V.toFinset ∪ W.toFinset from subset_union_right))
  exact (left.symm.trans right).drop old (R.spans_of_subset subset_union_right)
    ((F.support c ci).up (union_subset_union (Subset.refl _) subset_union_left))
    ((G.support c ci).up (union_subset_union (Subset.refl _) subset_union_right))

theorem Link.images {A : Type*} {I : Finset A} {f g : A → X}
    (eq : ∀ c ∈ I, R.Link S (f c) (g c)) :
    (R.cut S).r (I.image f) = (R.cut S).r (I.image g) := by
  have both (a b : A → X) (e : ∀ c ∈ I, R.Link S (a c) (b c)) :
      R.Spans (I.image a ∪ S) (I.image b ∪ S) := by
    apply Spans.union _ (R.spans_of_subset subset_union_right)
    intro x hx
    obtain ⟨c,ci,rfl⟩ := mem_image.mp hx
    exact (e c ci).xy.up (insert_subset (mem_union_left _ (mem_image_of_mem _ ci))
      subset_union_right)
  apply Nat.add_right_cancel (m := R.r S)
  rw [cut_rank,cut_rank]
  exact (both _ _ eq).same (both _ _ fun c ci => (eq c ci).symm)

theorem Adds.preserve_cut {D : Finset X} (fresh : R.Adds (S ∪ E) W)
    (sub : R.Spans (S ∪ E) D) :
    (R.cut (W.toFinset ∪ S)).r D = (R.cut S).r D := by
  have h := fresh.over_span (sub.union (R.spans_of_subset subset_union_left))
  have g := fresh.weaken (show S ⊆ S ∪ E from subset_union_left)
  have e := R.cut_rank (W.toFinset ∪ S) D
  rw [union_left_comm D,show R.r (W.toFinset ∪ (D ∪ S)) = _ from h,
    show R.r (W.toFinset ∪ S) = _ from g] at e
  have := R.cut_rank S D
  omega

theorem Realizes.agree (F : Realizes I V f) (G : Realizes I W g)
    (both : R.Adds (data I) (V ++ W)) :
    (R.cut V.toFinset).r (I.image f) = (R.cut W.toFinset).r (I.image g) := by
  have joint := both.weaken (base_data I)
  have eq := Link.images (F.common G both)
  rw [joint.after.preserve_cut G.spans,union_comm,joint.before.preserve_cut F.spans] at eq
  exact eq

theorem Realizes.old (F : Realizes I V f) (all : ∀ c ∈ I, c.U.toFinset ⊆ W.toFinset)
    (old : R.Adds (base I) W) (more : R.Adds (W.toFinset ∪ base I) V) :
    (R.cut V.toFinset).r (I.image f) = (R.cut W.toFinset).r (I.image Code.pt) := by
  have oldspan : R.Spans (W.toFinset ∪ base I) (I.image Code.pt) := by
    intro x hx
    obtain ⟨c,ci,rfl⟩ := mem_image.mp hx
    rw [union_comm]
    exact c.support.up (union_subset_union (uses ci) (all c ci))
  have eq := Link.images (S := W.toFinset ∪ V.toFinset)
    (fun c ci => (F.link c ci).up (union_subset_union (all c ci) (Subset.refl _)))
  rw [(old.merge more).before.preserve_cut F.spans,union_comm,more.preserve_cut oldspan] at eq
  exact eq.symm

end QIso.Geometry.Rank
