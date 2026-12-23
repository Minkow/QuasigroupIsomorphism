import Quasigroup.TensorProblem

/-! The two recursive problems for one cut. Their coefficient spaces,
actions, groups and maps are constructed from the parent problem.
The second generating list is obtained only after a quotient hit. -/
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

structure Division (Q : Problem.{u,v,w} p) (s : Q.Input) where
  H : Subgroup Q.G
  t : ℕ
  cosets : Patch.Restriction H s.val t
  U : Submodule (ZMod p) Q.X
  stable : InvariantUnder H U.toAddSubgroup
  top : Budget.Cut p Q.a (finrank (ZMod p) (Q.X ⧸ U)) t
  bot : Budget.Cut p Q.a (finrank (ZMod p) U) t


namespace Division
variable (d : Q.Division s)

abbrev patch := Q.P.on d.H
abbrev rel : Section d.H (Q.X ⊗[ZMod p] Q.Y) Q.M := Q.R.restrict d.H
abbrev D := inducedStep d.U d.stable d.rel
abbrev invariant : InvariantUnder d.H d.D := induced_stable d.U d.stable d.rel

def upper : Problem.{u,v,w} p := by
  letI := above d.U d.stable
  letI := (d.patch.bySpace d.invariant).act
  exact {
    G := d.H
    X := Q.X ⧸ d.U
    Y := Q.Y
    M := Q.M ⧸ d.D
    R := firstFactor d.U d.stable d.rel d.patch
    P := (d.patch.bySpace d.invariant).descend }

def lower : Problem.{u,v,w} p := by
  letI := below d.U d.stable
  letI := d.patch.subaction d.invariant
  exact {
    G := d.patch.through d.invariant
    X := d.U
    Y := Q.Y
    M := d.D
    R := secondFactor d.U d.stable d.rel d.patch
    P := d.patch.restricted d.invariant }

theorem smaller_upper : d.upper.rank < Q.rank := Budget.smaller d.top
theorem smaller_lower : d.lower.rank < Q.rank := Budget.smaller d.bot

theorem cosets_pos : 1 ≤ d.t := by
  obtain ⟨_,ht,_⟩ := d.cosets.cover 1
  exact (List.length_pos_of_mem ht).trans_le d.cosets.number

theorem pays : 1 + d.t*(d.upper.limit + d.lower.limit) ≤ Q.limit :=
  Budget.combine (Fact.out : p.Prime).two_le d.top d.bot d.cosets_pos

def visit (up : d.upper.Algorithm) (down : d.lower.Algorithm)
    (w : Q.M) : d.patch.Counted w (d.upper.limit + d.lower.limit) :=
  d.patch.countedSplit w d.invariant
    (up ⟨d.cosets.generators,d.cosets.generates⟩ ((QuotientAddGroup.mk' d.D) w))
    (fun S h v => down ⟨S,h⟩ v)

def join (up : d.upper.Algorithm) (down : d.lower.Algorithm) : Q.Run :=
  fun v => (d.cosets.combineCalls Q.P v (d.visit up down)).widen d.pays

theorem actual (up : d.upper.Algorithm) (down : d.lower.Algorithm) (v : Q.M) :
    (d.join up down v).calls = 1 +
      (d.cosets.reps.map (fun g => (d.visit up down (Q.P.reset g v)).calls)).sum := rfl

end Division
end Problem
end QIso.Tensor
