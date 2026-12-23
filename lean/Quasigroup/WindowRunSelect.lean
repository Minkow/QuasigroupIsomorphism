import Quasigroup.WindowRunWinner

/-! For a fixed listing, the direction table returned here is indexed by the exact output of compute. Only the Boolean equality routine and the single-letter scalar action are required by that program. -/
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

variable [DecidableEq I] (hc : 2 ≤ b) (hm : 0 < m) (live : m ≤ 2*b^2*D.card)
    (upper : Fintype.card A ≤ 2*b^3*m) (seen : ∀ i ∈ D, ∃ a, π a = some (name i))
    (fit : 2^60 * budget p R.gap ≤ s)

noncomputable def chooseBlock (F : Words.Alphabet R p)
    (all : ∀ a, a ∈ names) (len : names.length = Fintype.card A)
    (h : Reliable R same) (hc : 2 ≤ b) (hm : 0 < m) (live : m ≤ 2*b^2*D.card)
    (upper : Fintype.card A ≤ 2*b^3*m) (seen : ∀ i ∈ D, ∃ a, π a = some (name i))
    (fit : 2^60 * budget p R.gap ≤ s) : Words.Selection F π D name m b :=
  (solve F all len h fit).location all h fit hc hm live upper seen

variable (all : ∀ a, a ∈ names) (len : names.length = Fintype.card A)
    (h : Reliable R same)

theorem carrier :
    (chooseBlock F all len h hc hm live upper seen fit).V = ↥(compute names F.mul same) :=
  rfl

theorem source :
    (chooseBlock F all len h hc hm live upper seen fit).origin =
      winner names (not_nil all) same F.mul (bound names (check F.mul same))
        (check F.mul same) π D name :=
  rfl

theorem members :
    (chooseBlock F all len h hc hm live upper seen fit).selected =
      indices names same (compute names F.mul same)
        (word (bound names (check F.mul same)) names (check F.mul same) F.mul)
        π D name (chooseBlock F all len h hc hm live upper seen fit).origin := by
  let o := solve F all len h fit
  letI := o.answer.group
  have cap : 1+limit p R.gap ≤ s := by
    have l := (Words.Alphabet.ample fit).1
    have u := (Words.Alphabet.ample fit).2
    omega
  exact (indices_eq o.answer.T all h cap o.rep _).symm

end QIso.WindowRun

