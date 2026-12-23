import Quasigroup.SolubleOrder
import Quasigroup.SolubleTheorem

/-! Removal of both numerical inputs for the permutation recursion.
The bound applies even when the kernel on positions is nonsoluble. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble
open Equiv MulAction Subgroup Factors Overlap
universe u v
variable {X : Type u} {J : Subgroup (Perm X)} {E : Type u} [Group E]

theorem primitive_ten [Finite X] [Nonempty X] [IsSolvable J] [IsPreprimitive J X]
    [Nontrivial J] : Nat.card J ≤ Nat.card X ^ 10 := by
  obtain ⟨M,p,n,c,e⟩ := minimal_abelian J
  have t := normal_transitive c.nonzero
  haveI : Nontrivial M := (nontrivial_iff_ne_bot _).mpr c.nonzero
  haveI := solvable_of_surjective (conjugate M).rangeRestrict_surjective
  have k := Linear.from_bits (Linear.irreducible_order e c.irreducible)
  rw [normal_size e t] at k
  rw [←(conjugate M).ker.card_mul_index,index_ker,pow_succ' _ 9]
  exact Nat.mul_le_mul (central_size t) k

open Short Schreier Finset Glue
section
variable {G : Type u} [Group G] {Y : Type v} [MulAction G Y]
variable [DecidableEq Y] {S : List G} {D : Finset Y} {R : Finset (Y × Y)}

theorem Division.ten (d : Division S D R) (h : SolubleOn S Y) :
    Nat.card d.action.range ≤ (blocks D R).card^10 := by
  rcases subsingleton_or_nontrivial d.action.range with t|t
  · rw [Nat.card_unique]
    exact pow_pos (lt_trans Nat.zero_lt_one d.many) _
  letI := d.nonempty_labels
  letI := d.primitive_if_moves
  letI := d.solvable h
  have q := primitive_ten (J := d.action.range)
  have m : Nat.card (Label D R) = (blocks D R).card := by
    rw [Label,Nat.card_eq_fintype_card,Fintype.card_coe]
  rwa [m] at q

theorem ten (h : SolubleOn S Y) (n : ℕ) : Bound S Y 10 n :=
  fun _ le _ _ _ d => d.ten (h.restrict le)

variable {P : Y → G → Prop} {U : List Y} (atom : Atomic G Y)
    {member : G → List G → Bool}

theorem solve_ten (ok : ∀ g s, member g s = true ↔ g ∈ groupOf s)
    (task : Local P) (one : Single P atom) (u : G) (inv : Invariant S U.toFinset)
    (sol : SolubleOn S Y) :
    let r := execute atom member u S U
    (reply r.state).Correct (GoalAt P u S U) ∧
      r.nodes ≤ U.toFinset.card^12 ∧ r.leaves ≤ U.toFinset.card^11 :=
  bounded atom ok task one u inv (ten sol _)

end

end QIso.Soluble
