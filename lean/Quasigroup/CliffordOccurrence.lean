import Quasigroup.AlignmentFresh
import Quasigroup.CliffordExact

/-! Check the large-action hypothesis on every live occurrence, allowing multiplicities. The single inequality 35d ≤ ℓ² suffices for the strict order test and the required rank. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Clifford
open Submodule Module
universe u v w t
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V]
  {R : Type w} [Ring R] [Module R V]

open Tensor Tensor.Problem Tensor.Problem.NaturalAction CyclicScan Subgroup
  Cut Moving
variable {p : ℕ} [Fact p.Prime] {Q : Problem.{u,v,w} p}
  {m l c d : ℕ}

open Separation
namespace Family
variable {W I : Type u} [Group W] [Finite W] [Fintype I]
  (F : Family.{u,u,u} W I p) (vol : ∑ i, (F.Q i).a ≤ d)
  (room : needed c d ≤ l^2) (law : PrimitiveLaw.{u,u,u} p c)

def active (i : I) := Cut.scalar (Cut.read (F.table vol room law)) i ≠ ⊤

theorem active_live {i : I} (k : F.active vol room law i) :
    Live (F.Q i) (p^(l^2)) := by
  apply live_of_row (F.filter vol room law i) (F.each i) (F.gate vol room i)
  intro e
  haveI : Subsingleton (F.table vol room law i).R := by
    change Subsingleton ↥(Clifford.row _ _ _).R
    rw [e]
    infer_instance
  exact k (top_unique fun _ _ => mem_center_iff.mpr fun _ => Subsingleton.elim _ _)

def model (i : I) (k : F.active vol room law i) : Realization (retained (F.Q i) (p^(l^2))) :=
  ((F.active_live vol room law k).realize (F.pos i) (F.dimension vol i)
    (Nat.pow_le_pow_right (Fact.out : p.Prime).pos room) (F.irr i) (F.prim i)).some

variable (cap : 35*d ≤ l^2) {i : I} (k : F.active vol room law i)
include cap

theorem rank (k : F.active vol room law i) :
    35 < (F.model vol room law i k).rank := by
  by_contra! e
  have b := Nat.mul_le_mul (F.dimension vol i) e
  rw [mul_comm d] at b
  exact (F.active_live vol room law k).order.not_ge
    ((F.model vol room law i k).price.trans
      (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (b.trans cap)))

theorem reading (k : F.active vol room law i) :
    Nonempty (F.model vol room law i k).Split :=
  (F.model vol room law i k).reading (F.irr i) (F.prim i)
    ((by decide : 9 ≤ 35).trans (F.rank vol room law cap k).le)

theorem above (k : F.active vol room law i) :
    p^(35 * finrank (ZMod p) (F.model vol room law i k).E.U) <
    Nat.card (retained (F.Q i) (p^(l^2))) :=
  lt_of_le_of_lt (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
    ((Nat.mul_le_mul_left 35 ((F.model vol room law i k).E.dimension.trans
      (F.dimension vol i))).trans cap)) (F.active_live vol room law k).order

end Family

end QIso.Clifford

