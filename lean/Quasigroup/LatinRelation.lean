import Quasigroup.LatinAction

/-! Transport of the ternary relation is equivalent to isotopy with one parastrophe of the target. Identity, composition and inversion are explicit on tagged symbols. -/
set_option autoImplicit false
namespace QIso.Latin
open Equiv Finset Miller Schreier Short Glue
universe u v w
variable {α : Type u} [DecidableEq α] [Fintype α]
  {P Q R : Table α} {n : ℕ}
variable {σ τ : Roles} {p q : Labels α} {a : Triple α}
  {g h : Perm (Point α)} (d : Miller.Order α)

section
omit [Fintype α] [DecidableEq α]

theorem Valid.one (P : Table α) : Valid P P 1 (fun _ => 1) :=
  fun _ => Iff.rfl

theorem Valid.mul (u : Valid Q R σ p) (v : Valid P Q τ q) :
    Valid P R (σ*τ) (fun i => p (τ i)*q i) := by
  intro x
  rw [composed]
  exact (v x).trans (u _)

theorem Valid.inv (u : Valid P Q σ p) :
    Valid Q P σ⁻¹ (fun i => (p (σ⁻¹ i))⁻¹) := by
  intro x
  rw [u,undone]

theorem valid_iff (P Q : Table α) (p : Labels α) :
    Valid P Q 1 p ↔ P.Isotopy Q (p 0) (p 1) (p 2) := by
  constructor
  · intro u x y
    exact (show Q.mul (p 0 x) (p 1 y) = p 2 (P.mul x y) from
      (u (three x y (P.mul x y))).mp rfl).symm
  intro t a
  change P.mul (a 0) (a 1) = a 2 ↔ Q.mul (p 0 (a 0)) (p 1 (a 1)) = p 2 (a 2)
  rw [← t]
  exact (p 2).injective.eq_iff.symm

end

omit [Fintype α] in
theorem parastrophe (P Q : Table α) (σ : Roles) (p : Labels α) :
    Valid P Q σ p ↔ P.Isotopy (rotate d Q σ) (p 0) (p 1) (p 2) := by
  rw [← valid_iff]
  exact forall_congr' fun x => iff_congr Iff.rfl (cell_iff d Q σ _).symm

end QIso.Latin

