import Supplement.Outer.Classical
import Supplement.Index.Isometries

/-!
# Counting graph and field actions

Comparing two representatives with the same field twist gives
a linear representative of the ratio. For a linear row there
are at most two possible orientations. In the polar case every
automorphism can be represented directly.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index
open Module Subgroup Isometry Sesqui Outer
universe u
variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
variable (T : Subgroup (V ≃ₗ[K] V))

abbrev Straight := {a : MulAut (T ⧸ center T) // Direct T.subtype a}
abbrev Matrices := {a : MulAut (T ⧸ center T) // By T ⊤ a}

variable [Finite T]

theorem graph_cost [FiniteDimensional K V] (h : ∀ a, Realizes T.subtype a) :
    Nat.card (MulAut (T ⧸ center T)) ≤ 2 * Nat.card (Straight T) := by
  let l (a : MulAut (T ⧸ center T)) := decide (Direct T.subtype a)
  have e (a b) (t : l a = l b) : Direct T.subtype (b⁻¹*a) := by
    by_cases v : Direct T.subtype a
    · have p : Direct T.subtype b := of_decide_eq_true (t.symm.trans (decide_eq_true v))
      exact ((direct_closed _).inv p).comp v
    have r : ¬ Direct T.subtype b := fun u => v (of_decide_eq_true (t.trans (decide_eq_true u)))
    exact two_reversals (reverse_inv ((h b).resolve_left r)) ((h a).resolve_left v)
  simpa using difference_count id Function.injective_id l (Direct T.subtype) e

variable [Finite K]

theorem field_cost : Nat.card (Straight T) ≤ Nat.card K * Nat.card (Matrices T) := by
  choose A h using fun a : Straight T => a.property
  let l (a : Straight T) := (A a).field.toMonoidHom
  letI := finite_chars K K
  have ratio (a b : Straight T) (t : l a = l b) : By T ⊤ (b.val⁻¹ * a.val) := by
    have r (c : K) : (A a).field c = (A b).field c := DFunLike.congr_fun t c
    let f := (A a).e.trans (A b).e.symm
    have lin (c : K) (x : V) : f (c • x) = c • f x := by
      change (A b).e.symm ((A a).e (c • x)) = c • (A b).e.symm ((A a).e x)
      apply (A b).e.injective
      rw [AddEquiv.apply_symm_apply,(A a).scale,(A b).scale,AddEquiv.apply_symm_apply,r]
    let g : V ≃ₗ[K] V := { f with map_smul' := lin }
    have u : Implements a.val (A a).e := h a
    have v : Implements b.val (A b).e := h b
    exact ⟨g,mem_top _,v.inv.mul u⟩
  exact (difference_count Subtype.val Subtype.val_injective l (By T ⊤) ratio).trans
    (Nat.mul_le_mul_right _ (characters K K))

omit [Finite T] [Finite K] in
theorem unique_action {a b : MulAut (T ⧸ center T)} {f : V ≃+ V}
    (s : Implements a f) (r : Implements b f) : a = b := by
  apply MulEquiv.ext
  intro x
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (center T) x
  obtain ⟨v,t,p⟩ := s u
  obtain ⟨w,e,q⟩ := r u
  have z : v = w := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro y
    obtain ⟨y,rfl⟩ := f.surjective y
    exact (p y).symm.trans (q y)
  subst w
  exact t.trans e.symm

omit [Finite T] [Finite K] in
theorem matrices_inj (f : Matrices T → (V ≃ₗ[K] V))
    (s : ∀ a, Implements a.val (f a).toAddEquiv) : Function.Injective f := by
  intro a b e
  exact Subtype.ext (unique_action T (s a) (e.symm ▸ s b))

end QIso.Supplement.Index
