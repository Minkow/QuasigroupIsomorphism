import Quasigroup.EnergyIntercepts

/-! Affine agreement from additive energy. A partial graph loses the one product factor supplied by entropy. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Energy
open Finset
universe u v w t
variable {A : Type u} [AddCommGroup A] {B : Type v} [AddCommGroup B]
  [Fintype A] [Fintype B] {m : ℕ}
  (D : Scale (A × B)) (S : Finset (A × B))

theorem graph_agreement (sq : Squarefree D.m) (u : UniqueInputs S) {δ : ℝ}
    (p : S.Nonempty) (q : 0 < δ) (e : δ*num S^3 ≤ power S) :
    ∃ (L : A →+ B) (b : B), num S ≤ lossFactor D δ * freq S (shift L) b := by
  obtain ⟨H,x,a,v⟩ := concentrate S D p q e
  obtain ⟨L,h⟩ := slope H sq D.kills
  obtain ⟨b,_,c⟩ := intercept H S x L u h a
  refine ⟨L,b,?_⟩
  apply le_of_mul_le_mul_right _ (show 0 < (Nat.card H : ℝ) from Nat.cast_pos.mpr Nat.card_pos)
  exact (v.trans (mul_le_mul_of_nonneg_left c (loss_pos D q).le)).trans_eq (by ring)

variable (f : A → B) (P : A → Prop)
def agrees (L : A →+ B) (b : B) (x : A) := P x ∧ f x = L x + b

omit [Fintype B] [AddCommGroup A] [AddCommGroup B] in
theorem partial_unique : UniqueInputs (graph f P) := by
  intro x i y j e
  obtain ⟨a,_,rfl⟩ := mem_image.mp i
  obtain ⟨b,_,rfl⟩ := mem_image.mp j
  exact congrArg (fun z => (z,f z)) e

open Fourier
omit [Fintype B] [AddCommGroup B] in
theorem population : num (graph f P) = density P * Fintype.card A := by
  rw [density_card,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),num,graph,
    card_image_of_injective]
  exact fun _ _ e => congrArg Prod.fst e

omit [Fintype B] in
theorem hits_eq (L : A →+ B) (b : B) :
    freq (graph f P) (shift L) b = density (agrees f P L b)*Fintype.card A := by
  have eq : (graph f P).filter (fun z => shift L z = b) = graph f (agrees f P L b) := by
    ext ⟨x,y⟩
    simp only [graph,mem_filter,mem_image,mem_univ,true_and,Prod.mk.injEq]
    have t : shift L (x,y) = b ↔ y = L x + b := sub_eq_iff_eq_add'
    rw [t]
    constructor
    · rintro ⟨⟨u,w,rfl,rfl⟩,a⟩
      exact ⟨u,⟨w,a⟩,rfl,rfl⟩
    rintro ⟨u,⟨w,a⟩,rfl,rfl⟩
    exact ⟨⟨u,w,rfl,rfl⟩,a⟩
  rw [freq,eq,population]

end QIso.Energy

