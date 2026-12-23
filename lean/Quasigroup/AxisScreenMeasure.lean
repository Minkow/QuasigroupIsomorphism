import Quasigroup.AxisScreenCommon

/-! Combine a common projected distribution with uniform kernel choices. The successful fibres may vary in size. A homomorphic image inherits the same exponent. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisScreen
open Subgroup AxisRank AxisOrbit Cross
universe u v w
variable {G W B : Type u} [Group G] [Group W] [Group B]
    {p l q d a r h b : ℕ} {s : Fin 3 → G}
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 15400
set_option synthInstance.maxHeartbeats 190000

theorem index [Finite G] (H : Subgroup G) (K : Subgroup G) : H.relIndex K ≤ H.index := by
  rw [←relIndex_top_right H]
  exact relIndex_le_of_le_right le_top (positive _ _).ne'

theorem Covered.map [Finite W] (u : Covered s p d a h) (f : G →* W) :
    Covered (f ∘ s) p d a h := by
  obtain ⟨Y,fy,ny,z,ok⟩ := u
  refine ⟨Y,fy,ny,f ∘ z,fun H low => ?_⟩
  have small : (H.comap f).index ≤ 2^d := by
    rw [index_comap]
    exact (index _ _).trans low
  apply (ok _ small).mono
  intro y hit
  have eq : turn (f ∘ s) ((f ∘ z) y) = f ∘ turn s (z y) := by
    funext i
    simp [turn]
  rw [eq]
  exact pass_map f hit

open Finset
variable {Y Z : Type*} [Finite Y] [Finite Z] {P : Y → Prop} {Q : Y × Z → Prop}

theorem combine (u : draws Y P h) (v : ∀ y, P y → draws Z (fun z => Q (y,z)) b) :
    draws (Y × Z) Q (h+b) := by
  let A := {y // P y}
  let V := fun y : A => {z // Q (y.val,z)}
  let f : (Σ y : A, V y) → {t // Q t} := fun ⟨y,z⟩ => ⟨(y.val,z.val),z.property⟩
  have inj : Function.Injective f := by
    rintro ⟨⟨x,hx⟩,⟨z,hz⟩⟩ ⟨⟨x',hx'⟩,⟨z',hz'⟩⟩ e
    have k : (x,z) = (x',z') := congrArg Subtype.val e
    cases k; rfl
  letI := Fintype.ofFinite A
  have m : Nat.card A * Nat.card Z ≤ 2^b * Nat.card (Σ y : A, V y) := by
    rw [Nat.card_sigma,Nat.card_eq_fintype_card (α := A),mul_sum]
    refine le_trans (b := ∑ _ : A, Nat.card Z) ?_ (sum_le_sum (fun i _ => v i.val i.property))
    simp
  unfold draws
  rw [Nat.card_prod,pow_add]
  refine (Nat.mul_le_mul_right _ u).trans ?_
  rw [mul_assoc,mul_assoc]
  exact Nat.mul_le_mul_left _ (m.trans (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective f inj)))

end QIso.AxisScreen

