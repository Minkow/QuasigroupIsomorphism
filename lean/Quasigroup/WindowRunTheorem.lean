import Quasigroup.WindowRunOracle
import Quasigroup.WordCanonical

/-! Translate optimality on finite labels back to the original tables of short words. The order and number of blocks use the same minimizing table. -/
set_option autoImplicit false
namespace QIso.WindowRun
open Finset
universe u v
variable {Ω : Type v} {G : Type u} {p r : ℕ}
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 17200
set_option synthInstance.maxHeartbeats 295000

open Entropy Entropy.Window
open Words
variable {A : Type u} {s : ℕ} {R : Rules A s}
variable [DecidableEq A]
variable [Fintype A] {names : List A} {test : Form A p → Form A p → Bool}
variable [Nonempty A] [Fact p.Prime] (F : Words.Alphabet R p)

structure Answer (F : Words.Alphabet R p) (V : Type u) [Finite V] where
  [group : AddCommGroup V]
  T : Words.Table R V (limit p R.gap)
  greatest : T.Greatest
  generated : T.Generated
  killed : ∀ v : V, p • v = 0
  price : T.price ≤ 5*(limit p R.gap:ℝ)/32
  size : |logOrder V - Real.logb 2 (Fintype.card A)| ≤ T.price
  blocks : logValues T.block ≤ T.price + R.gap

theorem competition (fit : 2^60 * budget p R.gap ≤ s) :
    F.window.Selection (unit p) (limit p R.gap) := by
  have large := (Words.Alphabet.ample fit).1
  have room := (Words.Alphabet.ample fit).2
  have gap := F.gap (by omega)
  have cap : 4*limit p (F.window.deficit (unit p)) ≤ F.window.radius := by
    rw [gap]
    change 4*limit p R.gap ≤ s/2
    omega
  have q := Window.selection (Words.exponent (A := A) (p := p))
    (F.letters (by omega)) (F.neg (by omega)) cap
  rwa [gap] at q

variable {V : Type u} [Finite V] [AddCommGroup V]

noncomputable def restore (fit : 2^60 * budget p R.gap ≤ s)
    (S : F.window.Space V (limit p R.gap))
    (opt : F.window.Canonical (unit p) (limit p R.gap) S.code) : Answer F V := by
  have large := (Words.Alphabet.ample fit).1
  have room := (Words.Alphabet.ample fit).2
  have q := competition F fit
  have cap := q.room
  have hr : 2*limit p R.gap ≤ s := by omega
  let T := F.output S hr
  have hc : F.window.Canonical (unit p) (limit p R.gap) (F.realize T hr).code := by
    rw [show (F.realize T hr).code = S.code from F.realizes_output S hr]
    exact opt
  refine ⟨T,(F.greatest T hr room (by omega)).mpr hc,
    (F.generated T hr (by omega) (by omega)).mpr (q.optimal_generated _ hc.1),?_,?_,?_,?_⟩
  · intro x
    apply S.unique
    simp only [Function.comp_apply,← S.scales (by omega) p x,Words.exponent,S.zero]
  · rw [F.code_price T hr room (by omega)]
    exact q.low hc.1
  · rw [F.price T hr (by omega) (by omega)]
    exact ((F.realize T hr).bounds (F.letters (by omega)) (F.neg (by omega))
      (by omega) (by omega)).1
  · rw [F.price T hr (by omega) (by omega),F.block_size T hr (by omega) (by omega)]
    have b := ((F.realize T hr).bounds (F.letters (by omega)) (F.neg (by omega))
      (by omega) (by omega)).2
    rwa [F.gap (by omega)] at b

end QIso.WindowRun

