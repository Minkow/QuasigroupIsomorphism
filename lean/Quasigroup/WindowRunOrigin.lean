import Quasigroup.WindowRunDecode
import Quasigroup.OrbitSelection

/-! Count covered indices once each, regardless of how many names or witnesses match. For ties choose the first maximizing letter in the supplied order. -/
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

def hits (names : List A) (same : Multiset A → Multiset A → Bool)
    (C : Finset (Form A p)) (read : Form A p → Multiset A) (π : A → Option P)
    (v : A) (d : P) : Bool :=
  decide (0 < (C.filter fun x => names.any (fun a =>
    decide (π a = some d) && same {a} ({v} + read x))).card)

def indices (names : List A) (same : Multiset A → Multiset A → Bool)
    (C : Finset (Form A p)) (read : Form A p → Multiset A) (π : A → Option P)
    (D : Finset I) (name : I → P) (v : A) :=
  D.filter (fun x => hits names same C read π v (name x))

def first (names : List A) (h : names ≠ []) (f : A → ℕ) :=
  (names.argmax f).getD (names.head h)

omit [DecidableEq P] in
theorem not_nil [Nonempty A] (all : ∀ a, a ∈ names) : names ≠ [] := by
  rintro rfl
  obtain ⟨a⟩ := ‹Nonempty A›
  exact List.not_mem_nil (all a)

omit [DecidableEq P] in
theorem first_max [DecidableEq A] (h : names ≠ []) (all : ∀ a, a ∈ names)
    (f : A → ℕ) (a : A) : f a ≤ f (first names h f) := by
  unfold first
  cases e : names.argmax f with
  | none => exact (h (List.argmax_eq_none.mp e)).elim
  | some v => exact (List.argmax_eq_some_iff.mp e).2.1 a (all a)

variable {C : Finset (Form A p)} [AddCommGroup ↥C]
  (T : Words.Table R ↥C r) {read : Form A p → Multiset A}

theorem hits_eq (all : ∀ a, a ∈ names) (h : Reliable R same) (cap : 1+r ≤ s)
    (rep : ∀ x, T.rep x = read x.val) (v : A) (b : P) :
    hits names same C read π v b = true ↔ T.Hit π v b := by
  rw [hits,decide_eq_true_eq,Finset.card_pos]
  have valid (x : ↥C) (a : A) :
      same {a} ({v} + read x.val) = true ↔ T.Matches a v x := by
    rw [← rep x]
    exact h _ _ (by simp; omega) (by simp; have := T.short x; omega)
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨hx,ha⟩ := Finset.mem_filter.mp hx
    obtain ⟨a,_,e⟩ := List.any_eq_true.mp ha
    rw [Bool.and_eq_true,decide_eq_true_eq] at e
    exact ⟨⟨x,hx⟩,a,e.1,(valid ⟨x,hx⟩ a).mp e.2⟩
  rintro ⟨x,a,ea,ha⟩
  exact ⟨x.val,Finset.mem_filter.mpr ⟨x.property,List.any_eq_true.mpr
    ⟨a,all a,by rw [Bool.and_eq_true]; exact ⟨decide_eq_true ea,(valid x a).mpr ha⟩⟩⟩⟩

theorem indices_eq (all : ∀ a, a ∈ names) (h : Reliable R same) (cap : 1+r ≤ s)
    (rep : ∀ x, T.rep x = read x.val) (v : A) :
    indices names same C read π D name v = T.taken π D name v := by
  ext x
  simp only [indices,Words.Table.taken,Finset.mem_filter,hits_eq T all h cap rep]

end QIso.WindowRun

