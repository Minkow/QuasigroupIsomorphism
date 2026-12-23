import Quasigroup.WindowRunPairs

/-! The interface to the short-word test charges a digit only at nonzero coefficients. All vectors passed to either dictionary are compared through this interface. -/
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

def encode (mul : ZMod p → A → A) (v : Form A p) : Multiset A :=
  ∑ a, if v a = 0 then 0 else ({mul (v a) a} : Multiset A)

def check (mul : ZMod p → A → A) (same : Multiset A → Multiset A → Bool)
    (v w : Form A p) : Bool := same (encode mul v) (encode mul w)

def data (r : ℕ) (names : List A) (test : Form A p → Form A p → Bool) :
    Data A (Form A p) p r :=
  ⟨names, single p, dictionary p r names, dictionary p (8*r) names, test⟩

def select [NeZero p] (names : List A) (test : Form A p → Form A p → Bool) :=
  (data (bound names test) names test).input.finish

def compute [NeZero p] (names : List A) (mul : ZMod p → A → A)
    (same : Multiset A → Multiset A → Bool) := select names (check mul same)

omit [DecidableEq A] in
theorem encode_eq (F : Words.Alphabet R p) (v : Form A p) : encode F.mul v = F.encode v := by
  unfold encode Words.Alphabet.encode Words.Alphabet.part Words.digit
  rfl

def Reliable (R : Rules A s) (same : Multiset A → Multiset A → Bool) : Prop :=
  ∀ a b, a.card ≤ s → b.card ≤ s → (same a b = true ↔ R.same a b)

omit [DecidableEq A] in
theorem check_agrees (F : Words.Alphabet R p) {same : Multiset A → Multiset A → Bool}
    (h : Reliable R same) : AgreesOn F.window s (check F.mul same) := by
  intro a b ha hb
  rw [check,encode_eq,encode_eq,h _ _ ha hb]
  exact (F.same_read ha hb).symm

theorem sound [Fact p.Prime] (F : Words.Alphabet R p)
    (all : ∀ a, a ∈ names) (len : names.length = Fintype.card A)
    (valid : AgreesOn F.window s test) (room : 8*r ≤ s) :
    (data r names test).Sound F.window (unit p) :=
  ⟨all,len,single_eq _,covers F all (by omega),covers F all room,
    fun a b ha hb => valid a b (ha.trans room) (hb.trans room)⟩

end QIso.WindowRun

