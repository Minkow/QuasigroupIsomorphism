import Quasigroup.WindowRunOrigin

/-! Locate a source block using just the emitted word table and the short equality test. The counting argument does not constrain the number of indices with the same name. -/
set_option autoImplicit false
namespace QIso.WindowRun
open Finset
universe u v
variable {Ω : Type v} {G : Type u} {p r : ℕ}
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 17200
set_option synthInstance.maxHeartbeats 295000

open Words Entropy Entropy.Window
universe w
variable {A : Type u} {I : Type v} {P : Type w} {s : ℕ} {R : Rules A s}
  {names : List A} {same : Multiset A → Multiset A → Bool}
  [DecidableEq P] {π : A → Option P} {D : Finset I} {name : I → P}

open Geometry.Estimates
variable [Fintype A] [DecidableEq A] [Nonempty A] [Fact p.Prime]
  {m b : ℕ} {F : Words.Alphabet R p} {test : Form A p → Form A p → Bool}

def winner (names : List A) (ne : names ≠ []) (same : Multiset A → Multiset A → Bool)
    (mul : ZMod p → A → A) (r : ℕ) (test : Form A p → Form A p → Bool)
    (π : A → Option P) (D : Finset I) (name : I → P) :=
  first names ne (fun v => (indices names same (driver r names test).finish
    (word r names test mul) π D name v).card)

namespace Output
variable (o : Output F r names test) (all : ∀ a, a ∈ names) (h : Reliable R same)
    (fit : 2^60 * budget p R.gap ≤ s)

include all h fit in
theorem maximum : letI := o.answer.group
    ∀ a, (o.answer.T.taken π D name a).card ≤
      (o.answer.T.taken π D name (winner names (not_nil all) same F.mul r test π D name)).card := by
  letI := o.answer.group
  have cap : 1+limit p R.gap ≤ s := by
    have l := (Words.Alphabet.ample fit).1
    have u := (Words.Alphabet.ample fit).2
    omega
  have e (v : A) := indices_eq (π := π) (D := D) (name := name)
    o.answer.T all h cap o.rep v
  intro a
  rw [← e,← e]
  exact first_max (not_nil all) all (fun v => (indices names same (driver r names test).finish
    (word r names test F.mul) π D name v).card) a

noncomputable def location (all : ∀ a, a ∈ names) (h : Reliable R same)
    (fit : 2^60 * budget p R.gap ≤ s)
    [DecidableEq I] (hc : 2 ≤ b) (hm : 0 < m) (live : m ≤ 2*b^2*D.card)
    (upper : Fintype.card A ≤ 2*b^3*m) (seen : ∀ i ∈ D, ∃ a, π a = some (name i))
    (o : Output F r names test) : Words.Selection F π D name m b := by
  letI := o.answer.group
  let v := winner names (not_nil all) same F.mul r test π D name
  have best := o.maximum (π := π) (D := D) (name := name) all h fit
  have big := (Words.Alphabet.ample fit).1
  have room := (Words.Alphabet.ample fit).2
  let T := o.answer.T
  have hit : D.card ≤ Nat.card (Set.range T.block) * (T.taken π D name v).card := by
    obtain ⟨x,_,e⟩ := T.largest (by omega) π D name seen
    exact e.trans (Nat.mul_le_mul_left _ (best x))
  refine ⟨_,T,v,o.answer.greatest,o.answer.generated,o.answer.killed,room,big,best,hit,?_,?_⟩
  · have a := retain (by omega) hm live hit
    have gap := (parameters (K := R.gap) (Fact.out (p := p.Prime)).two_le).2
    have blocks : logValues T.block ≤ T.price + R.gap := o.answer.blocks
    unfold logValues at blocks
    have price : T.price ≤ _ := o.answer.price
    linarith
  have a := log_times (by omega) (Fintype.card_pos (α := A)) upper
  have d := (abs_le.mp o.answer.size).2
  push_cast at a
  linarith [o.answer.price]

end Output

end QIso.WindowRun

