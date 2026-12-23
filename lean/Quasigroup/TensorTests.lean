import Quasigroup.TensorRestrictions
import Quasigroup.SlotOrder

/-! Every negative test has a semantic specification.  A successful
test already supplies a pair of genuine smaller tensor problems. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor
open Gluing Module Short
attribute [local instance] diagonal
universe u v w
variable {p : ℕ} [Fact p.Prime]

namespace Problem
variable {Q : Problem.{u,v,w} p} {s : Q.Input}
open Schreier CyclicScan

def NoSplit (H : Subgroup Q.G) :=
  ¬ ∃ (x : Q.X) (U : Submodule (ZMod p) Q.X), Balanced p ↥(H ⊓ stabilizes x) U

def Irreducible (Q : Problem.{u,v,w} p) :=
  ¬ Reducible (⊤ : Subgroup Q.G) p Q.X

abbrev imageSize (Q : Problem.{u,v,w} p) :=
  Nat.card (SmallSlot.action Q.G Q.X).range

variable (s : Q.Input) (L : List Q.X) (all : ∀ x, x ∈ L)

def tryFree [Fintype Q.X] :
    Q.Division s ⊕ PLift Q.Irreducible := by
  cases h : proper s.val L with
  | none =>
    refine .inr ⟨?_⟩
    have m := reducible_iff s.val p all
    rw [s.property,h] at m
    exact fun e => Bool.false_ne_true (m.mpr e)
  | some x =>
    have d := proper_space s.val p h
    rw [s.property] at d
    exact .inl (free s _ d.1 d.2.1 d.2.2)

def tryPaid [Fintype Q.X] (C : Q.Candidate) (pos : 0 < Q.a) :
    Q.Division s ⊕ PLift (NoSplit C.H) := by
  cases h : search (C.list s) L with
  | none =>
    refine .inr ⟨?_⟩
    have m := search_iff (C.list s) p all
    rw [C.generated,h] at m
    exact fun e => Bool.false_ne_true (m.mpr e)
  | some z =>
    obtain ⟨x,T⟩ := z
    have c := sound _ (selected _ h).2
    have d := dimension_of _ p c.1 c.2
    rw [stabilizer_gen,C.generated] at d
    exact .inl (C.paid s x _ d pos)

structure Base (Q : Problem.{u,v,w} p) (k : ℕ) : Prop where
  pos : 0 < Q.a
  big : p^k < Q.imageSize
  irr : Q.Irreducible
  rigid : NoSplit Q.whole.H

inductive Step (Q : Problem.{u,v,w} p) (s : Q.Input) (k : ℕ) where
  | small (cap : Q.imageSize ≤ p^k)
  | divide (d : Q.Division s)
  | large (b : Q.Base k)

def analyze [Fintype Q.X] (k : ℕ) : Q.Step s k := by
  cases tryFree s L all with
  | inl d => exact .divide d
  | inr f =>
    have m := SmallSlot.order_test L s.val (p^k) all s.property
    by_cases h : (SmallSlot.trace L s.val (p^k)).length ≤ p^k
    · exact .small (m.mp h)
    have big := lt_of_not_ge (mt m.mpr h)
    have pos := positive_of_large (Q := Q) big
    cases tryPaid s L all Q.whole pos with
    | inl d => exact .divide d
    | inr u => exact .large ⟨pos,big,f.down,u.down⟩

end Problem
end QIso.Tensor
