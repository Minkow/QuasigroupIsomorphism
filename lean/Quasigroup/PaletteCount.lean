import Quasigroup.PaletteFocus

/-! Multiply counts of distinct sets of slice colors. The slack in the final exponent pays one extra bit for rounding K+1 at every depth. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Palette
open Finset Plot
universe u v w i j z
variable {s t : Shape.{u}} {B C : Block.{u}} {Y : Type v} [DecidableEq Y]
  {K r W l d : ℕ}

def coeff (W : ℕ) := 1000*W^3
def cutoff (W l : ℕ) := 2^(coeff W*(l+1))
def charge (W l r : ℕ) := 2*coeff W*r*(l+r+1)

def Passed (W l : ℕ) (f : Cell s → Y) :=
  ∀ (p : Focus s) (x : p.Names),
    (observed (p.table f x)).card < (cutoff W (l+p.depth)+1)^2

theorem pass_down {f : Cell (B::s) → Y} (ok : Passed W l f) (w : B.V) :
    Passed W (l+1) (slice f w) := by
  intro p x
  have u := ok (.next p) (w,x)
  rw [Focus.depth,show l+(p.depth+1)=l+1+p.depth by omega] at u
  exact u

theorem class_price (u : 0 < W) :
    (cutoff W l+1)^2 ≤ 2^(2*coeff W*(l+2)) := by
  have v : 0 < coeff W := by unfold coeff; positivity
  have r : 1 ≤ cutoff W l := Nat.pow_pos (by decide)
  have z : cutoff W l+1 ≤ 2^(coeff W*(l+2)) := by
    refine (show _ ≤ cutoff W l*2 by omega).trans ?_
    unfold cutoff
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_add,Nat.mul_add]; omega)
  refine (Nat.pow_le_pow_left z _).trans_eq ?_
  rw [← pow_mul,show coeff W*(l+2)*2=2*coeff W*(l+2) by ring]

theorem increment : 2*coeff W*(l+2)+charge W (l+1) r ≤ charge W l (r+1) := by
  unfold charge
  rw [show 2*coeff W*(r+1)*(l+(r+1)+1) =
    2*coeff W*(l+2)+2*coeff W*r*(l+1+r+1)+2*coeff W*r by ring]
  exact Nat.le_add_right _ _

theorem count (u : 0 < W) (f : Cell s → Y) (ok : Passed W l f) :
    (observed f).card ≤ 2^charge W l s.length := by
  induction s generalizing l with
  | nil =>
    have h : observed f ⊆ {f 0} := by
      intro y v
      obtain ⟨x,_,rfl⟩ := mem_image.mp v
      exact mem_singleton.mpr (congrArg f (Plot.constant x))
    exact (card_le_card h).trans (by rw [card_singleton]; exact Nat.pow_pos (by decide))
  | cons B s ih =>
    have a : (observed (ranges f)).card ≤ 2^(2*coeff W*(l+2)) :=
      (ok .here PUnit.unit).le.trans (class_price u)
    have h := multiply f a fun x => ih _ (pass_down ok x)
    rw [← pow_add] at h
    exact h.trans (Nat.pow_le_pow_right (by decide) increment)

theorem failed {f : Cell s → Y} (bad : ¬Passed W l f) :
    ∃ (p : Focus s) (x : p.Names), ∀ xs : List p.axis.V, (∀ y, y ∈ xs) →
      ∃ D, inspect (p.table f x) xs (cutoff W (l+p.depth)) = some D ∧
        Bad (cutoff W (l+p.depth)) (p.read f x D) := by
  unfold Passed at bad
  push_neg at bad
  obtain ⟨p,x,e⟩ := bad
  refine ⟨p,x,?_⟩
  intro xs all
  cases u : inspect (p.table f x) xs (cutoff W (l+p.depth)) with
  | none => exact (not_lt.mpr e (absent _ xs all u)).elim
  | some D => exact ⟨D,rfl,found _ _ u⟩

end QIso.Palette

