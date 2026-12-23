import Quasigroup.JointLight

/-! The only paid split is an ambient vector stabilizer. A negative
scan immediately passes to the one-slot structural case. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L h a b : ℕ} (Q : Problem.{u,v,w} p)

open Schreier CyclicScan
variable {Q} {s : Q.Input} {k q : ℕ}


inductive Choice (Q : Problem.{u,v,w} p) (s : Q.Input) (k : ℕ) where
  | small (cap : Q.imageSize ≤ p^k)
  | cut (d : Q.Light s)
  | rigid (b : Q.Base k)

def decideSlot (s : Q.Input) (k : ℕ) : Q.Choice s k := by
  letI := Fintype.ofFinite Q.X
  let L : List Q.X := Finset.univ.toList
  have all : ∀ x, x ∈ L := fun _ => Finset.mem_toList.mpr (Finset.mem_univ _)
  cases f : proper s.val L with
  | some x =>
    have d := proper_space s.val p f
    rw [s.property] at d
    exact .cut (freeLight s _ d.1 d.2.1 d.2.2)
  | none =>
    have m := SmallSlot.order_test L s.val (p^k) all s.property
    by_cases h : (SmallSlot.trace L s.val (p^k)).length ≤ p^k
    · exact .small (m.mp h)
    have big := lt_of_not_ge (mt m.mpr h)
    have pos := positive_of_large (Q := Q) big
    cases e : search s.val L with
    | some z =>
      obtain ⟨x,T⟩ := z
      have c := sound _ (selected _ e).2
      have d := dimension_of _ p c.1 c.2
      rw [stabilizer_gen,s.property] at d
      exact .cut (paidLight s x _ d pos)
    | none =>
      have t := reducible_iff s.val p all
      have w := search_iff s.val p all
      rw [s.property,f] at t
      rw [s.property,e] at w
      exact .rigid ⟨pos,big,fun a => Bool.false_ne_true (t.mpr a),
        fun a => Bool.false_ne_true (w.mpr a)⟩

end QIso.Tensor.Problem
