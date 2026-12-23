import Quasigroup.ClusterLower
import Mathlib.FieldTheory.Finiteness

/-! The span estimates are needed only for individual output slots. Correlations between slots can only lower the joint count. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cluster
open Finset
universe u v w t s i j
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
variable {p : ℕ} [Fact p.Prime] {J : Type t} [Fintype J]
  {V : J → Type w} [∀ j, AddCommGroup (V j)] [∀ j, Module (ZMod p) (V j)]
  [∀ j, Fintype (V j)] (π : ∀ j, Y →+ V j)

def slot (p : ℕ) [Fact p.Prime] [∀ j, Module (ZMod p) (V j)] (S : Finset Y) (j : J) :=
  Submodule.span (ZMod p) ((π j) '' (S : Set Y))

def separates := Function.Injective (fun y => fun j => π j y)

omit [Fintype J] [∀ j, Fintype (V j)] in
theorem on_slot (S : Finset Y) (j : J) :
    ∀ y ∈ AddSubgroup.closure (S : Set Y), π j y ∈ slot π p S j := by
  have h : AddSubgroup.closure (S : Set Y) ≤ (slot π p S j).toAddSubgroup.comap (π j) :=
    (AddSubgroup.closure_le _).mpr fun x hx =>
      (show π j x ∈ slot π p S j from Submodule.subset_span ⟨x,hx,rfl⟩)
  exact fun _ m => h m

theorem joint (sep : separates π) (S : Finset Y) {k : ℕ}
    (h : ∀ j, Module.finrank (ZMod p) (slot π p S j) ≤ k) :
    Nat.card (AddSubgroup.closure (S : Set Y)) ≤ p^(k*Fintype.card J) := by
  let f : AddSubgroup.closure (S : Set Y) → ∀ j, slot π p S j :=
    fun y j => ⟨π j y.val,on_slot π S j _ y.property⟩
  have hf : Function.Injective f := by
    intro x y e
    exact Subtype.ext (sep (funext fun j => congrArg Subtype.val (congrFun e j)))
  have a := Nat.card_le_card_of_injective f hf
  rw [Nat.card_pi] at a
  calc
    _ ≤ _ := a
    _ ≤ ∏ _ : J, p^k := by
      apply prod_le_prod'
      intro j _
      rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_eq_fintype_card,ZMod.card]
      exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (h j)
    _ = _ := by rw [prod_const,card_univ,pow_mul]

variable (T : X → Finset Y)

theorem cap (sep : separates π) {t r k w : ℕ}
    (fiber : ∀ z, (T z).card ≤ w)
    (small : ∀ (x : Fin t → X) (a : Fin r → X) (j : J),
      ((observed T p x a).image (π j)).card ≤ r*p^t*w →
      Module.finrank (ZMod p) (slot π p (observed T p x a) j) ≤ k) :
    SpanBound T p r t (k*Fintype.card J) := by
  intro x a
  apply joint π sep
  intro j
  apply small
  apply card_image_le.trans
  simpa only [Fintype.card_fin] using count_observed T fiber p x a

end QIso.Cluster

