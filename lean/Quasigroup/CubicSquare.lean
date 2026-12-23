import Quasigroup.CubicQuotient

/-! A product of commuting differences of coprime orders is
injective on its own image. This also treats repeated labels. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cross
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {A B H R : Subgroup G}

local notation "End" => AddMonoid.End
variable {M : Type u} [AddCommGroup M] {x y : G} {U : AddSubgroup M}

variable {p l a b : ℕ}

variable {W : Type u} [Group W] {π : G →* W}

variable {I : Type w} {s : I → G} {t : Fin 3 → G} {ρ : Rep G M} {q d : ℕ}

theorem word_swap (comm : ∀ i j, Commute (s i) (s j)) (i : I) (L : List I) :
    Commute (act ρ (s i)-1) (word ρ s L) :=
  (word_comm L (fun j _ => comm i j)).sub_left (Commute.one_left _)

theorem word_drop (comm : ∀ i j, Commute (s i) (s j)) (cop : Nat.Coprime q (Nat.card M))
    (per : ∀ i, s i ^ q = 1) (L : List I) (X : End M)
    (z : word ρ s L*(word ρ s L*X) = 0) : word ρ s L*X = 0 := by
  induction L generalizing X with
  | nil => simpa only [word_nil,one_mul] using z
  | cons i L ih =>
    let U := act ρ (s i)
    let T := word ρ s L
    have e : Commute (U-1) T := word_swap comm i L
    change (U-1)*T*((U-1)*T*X) = 0 at z
    have h : U^q = 1 := by rw [←map_pow,per,map_one]
    rw [mul_assoc,mul_assoc,←mul_assoc T,←e.eq,mul_assoc (U-1) T] at z
    have k := no_drop cop (end_tor (fun _ : M => card_nsmul_eq_zero')) h z
    rw [word_cons,e.eq,mul_assoc]
    apply ih
    change T*(T*((U-1)*X)) = 0
    rw [←mul_assoc T (U-1) X,←e.eq,←mul_assoc T,←mul_assoc T,←e.eq,mul_assoc,mul_assoc]
    exact k

theorem word_zero (comm : ∀ i j, Commute (s i) (s j)) (cop : Nat.Coprime q (Nat.card M))
    (per : ∀ i, s i ^ q = 1) {L : List I}
    (z : word ρ s L * word ρ s L = 0) : word ρ s L = 0 := by
  simpa only [mul_one] using word_drop (ρ := ρ) comm cop per L 1 (by rw [mul_one,z])

theorem word_inverse (comm : ∀ i j, Commute (s i) (s j)) (L : List I) (X : End M)
    (z : word ρ s L*X = 0) : word ρ (fun i => (s i)⁻¹) L*X = 0 := by
  induction L generalizing X with
  | nil => exact z
  | cons i L ih =>
    have e : act ρ (s i)⁻¹-1 = -act ρ (s i)⁻¹ * (act ρ (s i)-1) := by
      rw [neg_mul,mul_sub,mul_one,←map_mul,inv_mul_cancel,map_one,neg_sub]
    have c (i j) := (comm i j).inv_inv
    rw [word_cons,(word_swap c i L).eq,mul_assoc]
    apply ih
    have p : Commute (act ρ (s i)⁻¹-1) (word ρ s L) :=
      (word_comm L (fun j _ => (comm i j).inv_left)).sub_left (Commute.one_left _)
    rw [←mul_assoc,←p.eq]
    rw [word_cons,mul_assoc] at z
    rw [e,mul_assoc,mul_assoc,z,mul_zero]

end QIso.Cross
