import Quasigroup.FinestSeries

/-! Concatenate a series in an invariant subspace and one in its quotient. A displacement word first acts on the quotient and then on the subspace. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Finest
open Module CyclicScan Subgroup
universe u v w
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
  {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]

open Tensor Tensor.Problem Clifford
variable {I : Type u}
open Gluing
variable [FiniteDimensional (ZMod p) V]

namespace Series
variable {D : Submodule (ZMod p) V} (h : InvariantUnder G D.toAddSubgroup)

def splice : letI := sub h
             letI := quot h
             Series p G D → Series p G (V ⧸ D) → Series p G V := by
  letI := sub h
  letI := quot h
  intro S T
  let A := Sum.elim S.A T.A
  refine {
    I := S.I ⊕ T.I
    A := A
    source := ?_
    dimension := ?_
    nil := ?_ }
  · rintro (i|i)
    · letI : DistribMulAction G D.toAddSubgroup := Tensor.Section.subAction h
      exact (Tensor.Section.subspace h).trans (S.source i)
    letI : DistribMulAction G (V ⧸ D.toAddSubgroup) :=
      ((Tensor.Section.neutral G V).bySpace h).act
    exact (Tensor.Section.quotient h (Tensor.Section.neutral G V)).trans (T.source i)
  · rw [Fintype.sum_sum_type]
    change ∑ i, (S.A i).size + ∑ i, (T.A i).size = _
    rw [S.dimension,T.dimension,add_comm,D.finrank_quotient_add_finrank]
  intro l idle len x
  rw [Fintype.card_sum] at len
  let n := Fintype.card T.I
  let r := l.take n
  let s := l.drop n
  have height : n ≤ l.length := by unfold n; omega
  have u : displace r x ∈ D := by
    apply (Submodule.Quotient.mk_eq_zero D).mp
    change D.mkQ (displace r x) = 0
    rw [←quot_word h]
    exact T.nil r (fun g a i => idle g (List.mem_of_mem_take a) (Sum.inr i))
      (by rw [show r = l.take n from rfl,List.length_take,min_eq_left height]) (D.mkQ x)
  have t := S.nil s (fun g a i => idle g (List.mem_of_mem_drop a) (Sum.inl i))
    (by simp only [s,List.length_drop,n]; omega) ⟨_,u⟩
  have z := congrArg Subtype.val t
  rw [sub_word h] at z
  have e : l = r ++ s := (List.take_append_drop n l).symm
  rw [e,join]
  exact z

end Series

end QIso.Finest

