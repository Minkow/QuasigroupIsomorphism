import Quasigroup.FinestFaith

/-! A word of displacements is zero if its first part lands in the invariant subspace and its remaining part is zero there. No complement is chosen. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Finest
open Module CyclicScan Subgroup
universe u v w
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
  {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]

open Tensor Tensor.Problem Tensor.Problem.NaturalAction Clifford
variable {I : Type u}

open Gluing Tensor

def displace (l : List G) (x : V) : V := l.foldl (fun y g => g • y - y) x

theorem join (l t : List G) (x : V) :
    displace (l ++ t) x = displace t (displace l x) := by
  simp only [displace,List.foldl_append]

variable {D : Submodule (ZMod p) V} (h : InvariantUnder G D.toAddSubgroup)

abbrev sub (h : InvariantUnder G D.toAddSubgroup) : DistribMulAction G D :=
  Tensor.Section.subAction h

abbrev quot (h : InvariantUnder G D.toAddSubgroup) : DistribMulAction G (V ⧸ D) :=
  ((Tensor.Section.neutral G V).bySpace h).act

theorem quot_move (g : G) (x : V) :
    letI := quot h
    g • D.mkQ x = D.mkQ (g • x) :=
  ((Tensor.Section.neutral G V).bySpace h).project g x

theorem quot_word (l : List G) (x : V) :
    letI := quot h
    displace l (D.mkQ x) = D.mkQ (displace l x) := by
  letI := quot h
  induction l generalizing x with
  | nil => rfl
  | cons g l ih =>
    change displace l (g • D.mkQ x - D.mkQ x) = _
    rw [quot_move,←map_sub,ih]
    rfl

theorem sub_word (l : List G) (x : D) :
    letI := sub h
    (displace l x).val = displace l x.val := by
  letI := sub h
  induction l generalizing x with
  | nil => rfl
  | cons g l ih => exact ih (g • x - x)

end QIso.Finest

