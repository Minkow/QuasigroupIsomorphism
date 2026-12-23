import Quasigroup.SolubleProduct

/-!
# Weighted composition series

Simple quotients are taken one at a time. The cost function may be
arbitrary on isomorphism classes. Later we use zero for the abelian
classes and the weight from §8 otherwise.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Factors
open Subgroup
universe u

structure Weight where
  value : ∀ (G : Type u) [Group G] [IsSimpleGroup G], ℝ
  iso : ∀ {G H : Type u} [Group G] [Group H] [IsSimpleGroup G] [IsSimpleGroup H],
    (G ≃* H) → value G = value H

inductive Series (w : Weight.{u}) : (G : Type u) → [Group G] → ℝ → Prop
  | nil {G : Type u} [Group G] [Subsingleton G] : Series w G 0
  | step {G T : Type u} [Group G] [Group T] [IsSimpleGroup T] {x : ℝ}
      (q : G →* T) (onto : Function.Surjective q) :
      Series w q.ker x → Series w G (x + w.value T)

variable {G H T : Type u} [Group G] [Group H] [Group T] {w : Weight.{u}} {x : ℝ}

theorem proper_kernel [Nontrivial T] {q : G →* T} (onto : Function.Surjective q) :
    q.ker ≠ ⊤ := by
  intro e
  obtain ⟨t,ne⟩ := exists_ne (1 : T)
  obtain ⟨g,rfl⟩ := onto t
  exact ne (MonoidHom.mem_ker.mp (by rw [e]; trivial))

theorem simple_quotient (G : Type u) [Group G] [Finite G] [Nontrivial G] :
    ∃ (T : Type u) (_ : Group T) (_ : IsSimpleGroup T) (q : G →* T), Function.Surjective q := by
  induction h : Nat.card G using Nat.strong_induction_on generalizing G with
  | h n ih =>
    by_cases simple : IsSimpleGroup G
    · exact ⟨G,_,simple,MonoidHom.id _,Function.surjective_id⟩
    have hn : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
      by_contra! hnone
      exact simple ⟨fun N nN => or_iff_not_imp_left.mpr (hnone N nN)⟩
    obtain ⟨N,hN,hb,ht⟩ := hn
    have small : Nat.card (G ⧸ N) < n := by
      rw [← h,← N.index_mul_card]
      change N.index < N.index * Nat.card N
      exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero index_ne_zero_of_finite)
        ((one_lt_card_iff_ne_bot N).mpr hb)
    haveI : Nontrivial (G ⧸ N) := by
      by_contra! eq
      apply ht
      apply top_unique
      intro g _
      rw [← QuotientGroup.ker_mk' N]
      exact MonoidHom.mem_ker.mpr (Subsingleton.elim _ _)
    obtain ⟨T,g,i,q,onto⟩ := ih _ small (G ⧸ N) rfl
    exact ⟨T,g,i,q.comp (QuotientGroup.mk' N),onto.comp (QuotientGroup.mk'_surjective _)⟩

theorem series_exists (w : Weight.{u}) (G : Type u) [Group G] [Finite G] :
    ∃ x, Series w G x := by
  induction h : Nat.card G using Nat.strong_induction_on generalizing G with
  | h n ih =>
    rcases subsingleton_or_nontrivial G with t|t
    · exact ⟨_,.nil⟩
    obtain ⟨T,g,i,q,onto⟩ := simple_quotient G
    have small : Nat.card q.ker < n := by
      rw [← h]
      exact lt_of_le_of_ne q.ker.card_le_card_group
        (fun e => proper_kernel onto (q.ker.eq_top_of_card_eq e))
    obtain ⟨a,sa⟩ := ih _ small q.ker rfl
    exact ⟨_,.step q onto sa⟩

theorem equiv_ker (q : G →* T) (e : G ≃* H) :
    Nonempty (q.ker ≃* (q.comp e.symm.toMonoidHom).ker) := by
  let φ : q.ker →* (q.comp e.symm.toMonoidHom).ker :=
    (e.toMonoidHom.comp q.ker.subtype).codRestrict _ (by
      intro g
      exact MonoidHom.mem_ker.mpr (by
        change q (e.symm (e g.val)) = 1
        rw [e.symm_apply_apply]
        exact g.property))
  refine ⟨MulEquiv.ofBijective φ ⟨?_,?_⟩⟩
  · intro x y eq
    exact Subtype.ext (e.injective (congrArg Subtype.val eq))
  · intro y
    exact ⟨⟨e.symm y.val,y.property⟩,Subtype.ext (e.apply_symm_apply _)⟩

namespace Series

theorem transport (m : Series w G x) (e : G ≃* H) : Series w H x := by
  induction m generalizing H with
  | nil =>
    letI := e.symm.injective.subsingleton
    exact .nil
  | step q onto _ ih =>
    obtain ⟨d⟩ := equiv_ker q e
    exact .step (q.comp e.symm.toMonoidHom) (onto.comp e.symm.surjective) (ih d)

theorem trivial [sub : Subsingleton G] (m : Series w G x) : x = 0 := by
  revert sub
  cases m with
  | nil => intro _; rfl
  | @step G' T _ _ _ _ q onto _ =>
    intro _
    exact (not_nontrivial_iff_subsingleton.mpr onto.subsingleton
      (inferInstance : Nontrivial T)).elim

theorem simple [hs : IsSimpleGroup G] (m : Series w G x) : x = w.value G := by
  revert hs
  cases m with
  | nil =>
    intro _
    exact (not_nontrivial_iff_subsingleton.mpr (inferInstance : Subsingleton G)
      (inferInstance : Nontrivial G)).elim
  | step q onto k =>
    intro _
    have hk := (inferInstance : q.ker.Normal).eq_bot_or_eq_top.resolve_right (proper_kernel onto)
    haveI : Subsingleton q.ker := hk.symm ▸ (inferInstance : Subsingleton ↥(⊥ : Subgroup G))
    rw [k.trivial,zero_add,w.iso (MulEquiv.ofBijective q
      ⟨(MonoidHom.ker_eq_bot_iff q).mp hk,onto⟩)]

end Series
end QIso.Factors
