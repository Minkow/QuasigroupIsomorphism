import Quasigroup.WindowRunTheorem

/-! All operations and representatives in the certified table are evaluated on the emitted codes. The only query to a caller is equality of two bounded words. -/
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

abbrev driver (r : ℕ) (names : List A) (test : Form A p → Form A p → Bool) :=
  (data r names test).input

def word (r : ℕ) (names : List A) (test : Form A p → Form A p → Bool)
    (mul : ZMod p → A → A) (x : Form A p) :=
  encode mul ((driver r names test).lift x)

def add (r : ℕ) (names : List A) (test : Form A p → Form A p → Bool)
    (x y : Form A p) :=
  let T := driver r names test
  T.view (T.lift x + T.lift y)

def neg (r : ℕ) (names : List A) (test : Form A p → Form A p → Bool) (x : Form A p) :=
  let T := driver r names test
  T.view (-T.lift x)

structure Output (F : Words.Alphabet R p) (r : ℕ) (names : List A)
    (test : Form A p → Form A p → Bool) where
  answer : Answer F ↥(driver r names test).finish
  rep : letI := answer.group
        ∀ x, answer.T.rep x = word r names test F.mul x.val
  zero : letI := answer.group
         (0 : ↥(driver r names test).finish).val = (driver r names test).view 0
  plus : letI := answer.group
         ∀ x y : ↥(driver r names test).finish, (x+y).val = add r names test x.val y.val
  inverse : letI := answer.group
            ∀ x : ↥(driver r names test).finish, (-x).val = neg r names test x.val

noncomputable def decode (all : ∀ a, a ∈ names) (len : names.length = Fintype.card A)
    (valid : AgreesOn F.window s test) (fit : 2^60 * budget p R.gap ≤ s) :
    Output F (limit p R.gap) names test := by
  let d := sound F all len valid (Words.Alphabet.ample fit).2
  have Q := competition F fit
  have hP := Words.exponent (A := A) (p := p)
  have hp := (Fact.out (p := p.Prime)).two_le
  have sm := (parameters (K := R.gap) hp).1
  letI := (d.table Q hP _ (lg_cover hp) sm).group
  let S := d.space Q hP _ (lg_cover hp) sm
  have hc := d.canonical Q hP _ (lg_cover hp) sm
  refine ⟨restore F fit S hc,?_,?_,?_,?_⟩
  · intro x
    rw [word,encode_eq]
    rfl
  · rfl
  · intro x y; rfl
  · intro x; rfl

noncomputable def solve (all : ∀ a, a ∈ names) (len : names.length = Fintype.card A)
    {same : Multiset A → Multiset A → Bool} (h : Reliable R same)
    (fit : 2^60 * budget p R.gap ≤ s) :
    Output F (bound names (check F.mul same)) names (check F.mul same) := by
  have valid := check_agrees F h
  have large := (Words.Alphabet.ample fit).1
  have room := (Words.Alphabet.ample fit).2
  rw [bound_eq F all (by omega) valid len]
  exact decode F all len valid fit

end QIso.WindowRun

