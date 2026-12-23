import Quasigroup.ThinningTranslation

/-! Filter the supplied linear rows by integer scores. Test translations by two products of natural numbers. No logarithm or complex character is evaluated by these functions. -/
set_option autoImplicit false
namespace QIso.Thinning
open Finset Fourier Fourier.Score Energy
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
  (A : Finset X) {B : Finset Y} {p : ℕ}
attribute [local instance] QIso.Interpolate.homEq
variable [Fact p.Prime] (L : List (X →+ ZMod p))

def rows :=
  L.toFinset.filter fun ξ => passes (mark A) (fun x => ξ x) (A.card^2) (Fintype.card X^2)

def test (r : ℕ) (h : X) :=
  let c := Fintype.card X * (cut A h).card
  decide (A.card^2 ≤ 2*c ∧ c ≤ 4*(r+1)*A.card^2)

def chooseShift (xs : List X) := xs.find? (test A (rows A L).card)

theorem measured (r : ℕ) (h : X) :
    test A r h = true ↔ mass A^2 ≤ 2*mass (cut A h) ∧
      mass (cut A h) ≤ 4*((r:ℝ)+1)*mass A^2 := by
  have y : 0 < (Fintype.card X:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [test,decide_eq_true_eq]
  simp only [mass,num,div_pow,← mul_div_assoc]
  have v (b : ℝ) : b/(Fintype.card X:ℝ) = Fintype.card X*b/(Fintype.card X:ℝ)^2 := by
    field_simp
  rw [v (2*(↑(cut A h).card)),v (↑(cut A h).card),
    div_le_div_iff_of_pos_right (by positivity),div_le_div_iff_of_pos_right (by positivity),
    show (Fintype.card X:ℝ)*(2*(cut A h).card)=2*(Fintype.card X*(cut A h).card:ℕ) by
      push_cast; ring]
  norm_cast

variable [Module (ZMod p) X] (full : ∀ y, y ∈ L)
open Shifts

include full
theorem exact_rows : rows A L = (band A p).image (row p) := by
  ext z
  obtain ⟨χ,rfl⟩ := (coordinates (n := p) (A := X)).surjective z
  have u : Function.Injective (row p (A := X)) := (coordinates (n := p) (A := X)).injective
  change row p χ ∈ _ ↔ row p χ ∈ _
  simp only [mem_image,u.eq_iff,exists_eq_right]
  simp only [rows,mem_filter,List.mem_toFinset,full,true_and,band,hits,mem_univ]
  rw [show table (fun _ : X => (0 : ZMod p)) χ = (fun x => row p χ x) from
    funext (fun _ => zero_add _)]

theorem row_count : (rows A L).card = (band A p).card := by
  rw [exact_rows A L full]
  exact card_image_of_injective _ (coordinates (n := p) (A := X)).injective

theorem exists_shift (v : A.Nonempty) (xs : List X) (all : ∀ x, x ∈ xs) :
    ∃ h, chooseShift A L xs = some h := by
  obtain ⟨h,m⟩ := translate (p := p) A v
  have t : test A (rows A L).card h = true := by
    rw [measured,row_count A L full]
    exact m
  cases e : chooseShift A L xs with
  | some x => exact ⟨x,rfl⟩
  | none => exact (List.find?_eq_none.mp e h (all h) t).elim

theorem selected {xs : List X} {h : X} (e : chooseShift A L xs = some h) :
    mass A^2 ≤ 2*mass (cut A h) ∧ mass (cut A h) ≤ 4*(num (band A p)+1)*mass A^2 := by
  have u := List.find?_some e
  rw [row_count A L full] at u
  exact (measured A _ _).mp u

end QIso.Thinning

