import Quasigroup.GreedyStart
import Quasigroup.QuadDiagonal

/-! Executable integration in the scalar group. Restrict the computed retraction to the zero section and use the equation of the extension. -/
set_option autoImplicit false
namespace QIso.Fourier.Greedy
open Finset
universe u v w t
variable {A : Type u} [AddCommGroup A] {n : ℕ} [NeZero n]
variable [DecidableEq A] (b : Sym n A) (l : List A)

scoped instance centralEq : DecidableEq b.Central := b.split.decidableEq

def complete : Rows b.Central n := fill (initial b.center) (l.map b.sectionAt)
def rounds := turns (initial b.center) (l.map b.sectionAt)

def values : A → ZMod n :=
  let R := complete b l
  fun x => read R (b.sectionAt x)

variable [Fintype A]

def solve : Option (A → ZMod n) :=
  if ∀ x, n.choose 2 • b.form x x = 0 then some (values b l) else none

variable [Module (ZMod n) A]

theorem value_eq (r : b.regular) (full : ∀ x, x ∈ l) :
    b.refines (values b l) := by
  letI : Module (ZMod n) b.Central := AddCommGroup.zmodModule (b.exponent_iff.mpr r)
  obtain ⟨f,h,e⟩ := retract b.center b.center_injective (l.map b.sectionAt)
  have y (x : A) : values b l x = f (b.sectionAt x) :=
    e _ (List.mem_map.mpr ⟨x,full x,rfl⟩)
  intro x z
  rw [y,y,y,b.equation,map_add,map_add,h]

theorem small (r : b.regular) : rounds b l ≤ (Fintype.card A).log2 := by
  letI : Module (ZMod n) b.Central := AddCommGroup.zmodModule (b.exponent_iff.mpr r)
  have e := bound b.center b.center_injective (l.map b.sectionAt)
  rw [Fintype.card_congr b.split,Fintype.card_prod,ZMod.card] at e
  exact (Nat.le_log2 Fintype.card_pos.ne').mpr
    (Nat.le_of_mul_le_mul_right e (NeZero.pos n))

theorem success (full : ∀ x, x ∈ l) {q : A → ZMod n} (e : solve b l = some q) :
    b.refines q ∧ rounds b l ≤ (Fintype.card A).log2 := by
  rw [solve] at e
  split at e
  next h =>
    obtain rfl := Option.some.inj e
    exact ⟨value_eq b l h full,small b l h⟩
  contradiction

theorem failure : solve b l = none ↔ ¬ ∃ q, b.refines q := by
  rw [b.scalar_iff,solve]
  split
  · exact iff_of_false (by simp) (not_not.mpr ‹_›)
  exact iff_of_true rfl ‹_›

end QIso.Fourier.Greedy

