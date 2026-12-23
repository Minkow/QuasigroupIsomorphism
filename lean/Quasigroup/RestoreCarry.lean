import Quasigroup.RestoreEntry
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.List.Forall2

/-! Order-sensitive transport for candidate formulas. No assumption is made here that the target data were obtained by the same analysis as the source. -/
set_option autoImplicit false
namespace QIso.Restore
universe u v w t
variable {A : Type u} {B : Type w} {Z : Type v}
  {l : List (Entry A Z)} {m : List (Entry B Z)}
  {p f : A → Z} {q h : B → Z} (e : A ≃ B)

def Correspond (g : Entry A Z) (k : Entry B Z) :=
  ∃ d : g.D ≃ k.D,
    (∀ x, k.read (e x) = d (g.read x)) ∧
    (∀ y, k.write (d y) = e (g.write y)) ∧
    (∀ y, k.value (d y) = g.value y)

variable {e}

theorem decisions {g : Entry A Z} {k : Entry B Z} (v : Correspond e g k) (x : A) :
    (k.Hit (e x) ↔ g.Hit x) ∧ k.value (k.read (e x)) = g.value (g.read x) := by
  obtain ⟨d,r,w,t⟩ := v
  simp only [Entry.Hit,r,w,e.injective.eq_iff,t,and_self]

variable [DecidableEq A] [DecidableEq B]

theorem cons (g : Entry A Z) (l : List (Entry A Z)) (p : A → Z) (x : A) :
    run (g::l) p x =
      if g.write (g.read x) = x then g.value (g.read x) else run l p x := by
  unfold run first
  rw [List.find?_cons]
  by_cases b : g.write (g.read x) = x <;> simp [b]

theorem maps (r : List.Forall₂ (Correspond e) l m)
    (v : ∀ x, q (e x) = p x) (x : A) : run m q (e x) = run l p x := by
  induction r with
  | nil => exact v x
  | @cons g k l m h _ ih =>
    obtain ⟨a,b⟩ := decisions h x
    unfold Entry.Hit at a
    rw [cons,cons,b,ih,if_congr a rfl rfl]

theorem transport (r : List.Forall₂ (Correspond e) l m)
    (v : ∀ x, q (e x) = p x) (s : run l p = f) (t : run m q = h) (x : A) :
    h (e x) = f x := by
  rw [← s,← t]
  exact maps r v x

end QIso.Restore

