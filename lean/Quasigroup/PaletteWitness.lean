import Quasigroup.PaletteStep

/-! A failed scan records the selected slot, only the preceding entries, and a row of observed labels. The corresponding target sets are explicit for all prefixes. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Palette
open Finset Plot
universe u v w i j z
variable {s t : Shape.{u}} {B C : Block.{u}} {Y : Type v}
  {K r W l d : ℕ}
open Fourier Predictor Forecast
variable {T n : ℕ}

structure Failure [DecidableEq Y] (W l : ℕ) (f : Cell s → Y) where
  pos : Focus s
  initial : pos.Names
  rowSet : Finset (Finset Y)
  record : inspect (pos.table f initial) (enumeration _) (cutoff W (l+pos.depth)) = some rowSet

theorem decision [DecidableEq Y] {f : Cell s → Y} :
    Nonempty (Failure W l f) ↔ ¬Passed W l f := by
  constructor
  · rintro ⟨b⟩ h
    have u := (exact_test _ (enumeration _) (all _)).mpr (h b.pos b.initial)
    rw [b.record] at u
    contradiction
  intro u
  obtain ⟨p,x,m⟩ := failed u
  obtain ⟨D,r,_⟩ := m (enumeration _) (all _)
  exact ⟨p,x,D,r⟩

namespace Failure
variable [DecidableEq Y] {f : Cell s → Y} (z : Failure W l f)

def source := z.pos.read f z.initial z.rowSet

def destination (e₀ : Move s t) (g : Cell t → Y) (x : (z.pos.send e₀).Names) :=
  (z.pos.send e₀).read g x z.rowSet

theorem violation : Bad (cutoff W (l+z.pos.depth)) z.source :=
  found _ _ z.record

variable {J : Type i} (H : Finset J) (g : J → Cell t → Y) (e₀ : Move s t)

theorem cover (a : Small t d) (c : H.card ≤ 2^(d*l)) :
    let q := z.pos.send e₀
    (q.casesFor H).card ≤ 2^(d*(l+z.pos.depth)) ∧
    ∀ j ∈ H, ∀ e : Move s t, (∀ x, g j (e.act x) = f x) →
      ∃ w ∈ q.casesFor H, w.1 = j ∧ Energy.carries
        (z.pos.rebase e q (z.pos.unique e e₀)).toEquiv z.source
        (z.destination e₀ (g w.1) w.2) :=
  z.pos.replay H e₀ a c f g z.initial z.rowSet

end Failure

theorem arity (h : Window T d) (a : s.length ≤ T) :
    (layout s (sideLen d)).length ≤ limitArity d := by
  rw [length_layout]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a)).trans (arities h).1

theorem first_price (h : Window T d) (a : s.length ≤ T) (f : Cell s → Y)
    (z : Failure W 1 (panel f (sideLen d))) :
    1+z.pos.depth ≤ limitArity d := by
  rw [add_comm]
  exact z.pos.depth_lt.trans_le (arity h a)

end QIso.Palette

