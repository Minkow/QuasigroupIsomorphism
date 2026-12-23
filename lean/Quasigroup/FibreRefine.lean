import Quasigroup.FibreSample

/-!
# Passing to a chosen subgroup in a local chart

One representative is chosen for each coset of A. The representative
map has no assumed additivity. Its errors cancel because only
differences with the same refined labels are compared.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Entropy.FibreChart
open Law
variable {Ω G I J : Type*} [AddCommGroup G] (A : AddSubgroup G)

def liftCoset (t : G ⧸ A) : G := (QuotientAddGroup.mk'_surjective A t).choose

theorem lift_eq (t : G ⧸ A) : QuotientAddGroup.mk' A (liftCoset A t) = t :=
  (QuotientAddGroup.mk'_surjective A t).choose_spec

def inside (x : G) : A :=
  ⟨x - liftCoset A (QuotientAddGroup.mk' A x), QuotientAddGroup.eq_iff_sub_mem.mp
    (lift_eq A _).symm⟩

theorem inside_diff (x y : G) (h : QuotientAddGroup.mk' A x = QuotientAddGroup.mk' A y) :
    A.subtype (inside A x - inside A y) = x - y := by
  change x - liftCoset A (QuotientAddGroup.mk' A x) -
    (y - liftCoset A (QuotientAddGroup.mk' A y)) = _
  rw [h,sub_sub_sub_cancel_right]

def fine (Z : Ω → I) (X : Ω → G) (a : Ω) := (quotient A X a,Z a)

theorem finer (D : AddSubgroup A) (Z : Ω → I) (X : Ω → G) (a b : Ω) :
    fine D (fine A Z X) (inside A ∘ X) a = fine D (fine A Z X) (inside A ∘ X) b ↔
    fine (D.map A.subtype) Z X a = fine (D.map A.subtype) Z X b := by
  simp only [fine,Prod.mk.injEq,quotient_eq,Function.comp_apply]
  have eq (h : X a - X b ∈ A) :
      inside A (X a) - inside A (X b) ∈ D ↔ X a - X b ∈ D.map A.subtype := by
    rw [← AddSubgroup.mem_map_iff_mem A.subtype_injective,
      inside_diff A _ _ (QuotientAddGroup.eq_iff_sub_mem.mpr h)]
  refine ⟨fun h => ⟨(eq h.2.1).mp h.1,h.2.2⟩,?_⟩
  intro h
  have hs : X a - X b ∈ A := by
    obtain ⟨x,_,hx⟩ := h.1
    exact hx ▸ x.property
  exact ⟨(eq hs).mpr h.1,hs,h.2⟩

variable (C : FibreChart Ω G I J)

theorem target_fine (a b : Ω × Ω)
    (h₁ : fine A C.label C.value a.1 = fine A C.label C.value b.1)
    (h₂ : fine A C.label C.value a.2 = fine A C.label C.value b.2) :
    fine A C.target C.total a = fine A C.target C.total b := by
  have e₁ := congrArg Prod.snd h₁
  have e₂ := congrArg Prod.snd h₂
  refine Prod.ext ((quotient_eq A C.total a b).mpr ?_) (C.labels a b e₁ e₂)
  rw [C.shift a b e₁ e₂,plus,plus,add_sub_add_comm]
  exact A.add_mem ((quotient_eq _ _ _ _).mp (congrArg Prod.fst h₁))
    ((quotient_eq _ _ _ _).mp (congrArg Prod.fst h₂))

def refine : FibreChart Ω A ((G ⧸ A) × I) ((G ⧸ A) × J) where
  label := fine A C.label C.value
  value := inside A ∘ C.value
  target := fine A C.target C.total
  total := inside A ∘ C.total
  labels := C.target_fine A
  shift := by
    intro a b h₁ h₂
    have ht := congrArg Prod.fst (C.target_fine A a b h₁ h₂)
    apply A.subtype_injective
    simp only [Function.comp_apply,plus]
    rw [inside_diff A _ _ ht, C.shift a b (congrArg Prod.snd h₁) (congrArg Prod.snd h₂),
      add_sub_add_comm,map_add,inside_diff A _ _ (congrArg Prod.fst h₁),
      inside_diff A _ _ (congrArg Prod.fst h₂),plus,plus,add_sub_add_comm]

variable [Fintype Ω] (μ : Law Ω)

theorem inner_cond (Z : Ω → I) (X : Ω → G) :
    μ.cond (inside A ∘ X) (fine A Z X) =
      μ.cond X Z - μ.cond (quotient A X) Z := by
  have h : μ.joint (inside A ∘ X) (fine A Z X) = μ.joint X Z := by
    apply Law.change
    intro a b
    simp only [Function.comp_apply,fine,Prod.mk.injEq]
    constructor
    · rintro ⟨e,h,k⟩
      apply And.intro _ k
      rw [← sub_eq_zero,← inside_diff A _ _ h,e,sub_self,map_zero]
    · rintro ⟨e,k⟩
      exact ⟨congrArg _ e,congrArg (QuotientAddGroup.mk' A) e,k⟩
  unfold Law.cond
  rw [h]
  change μ.joint X Z - μ.joint (quotient A X) Z = _
  ring

theorem fine_cond (D : AddSubgroup A) (Z : Ω → I) (X : Ω → G) :
    μ.cond (quotient D (inside A ∘ X)) (fine A Z X) =
      μ.cond (quotient (D.map A.subtype) X) Z - μ.cond (quotient A X) Z := by
  have h : μ.joint (quotient D (inside A ∘ X)) (fine A Z X) =
      μ.joint (quotient (D.map A.subtype) X) Z := μ.change (finer A D Z X)
  unfold Law.cond
  rw [h]
  change μ.joint _ _ - μ.joint (quotient A X) Z = _
  ring

theorem refine_score (D : AddSubgroup A) :
    (C.refine A).score μ D =
      C.score μ (D.map A.subtype) - 2 * μ.cond (quotient A C.value) C.label := by
  simp only [score,refine,fine_cond,bits,AddSubgroup.card_map_of_injective A.subtype_injective]
  ring

theorem refine_loss :
    (C.refine A).loss μ ⊤ = C.loss μ A := by
  rw [loss_top]
  simp only [refine,inner_cond,bits,AddSubgroup.card_top,loss]
  ring

theorem refine_drop :
    (C.refine A).drop μ = C.drop μ -
      ((μ.prod μ).cond (quotient A C.total) C.target -
        μ.cond (quotient A C.value) C.label) := by
  simp only [drop,refine,inner_cond]
  ring

theorem refine_best (opt : ∀ D, C.score μ A ≤ C.score μ D) (D : AddSubgroup A) :
    (C.refine A).score μ ⊤ ≤ (C.refine A).score μ D := by
  rw [score_top,refine_score]
  have h := opt (D.map A.subtype)
  unfold score at h ⊢
  rw [show bits (⊤ : AddSubgroup A) = bits A by simp [bits]]
  linarith

end QIso.Entropy.FibreChart
