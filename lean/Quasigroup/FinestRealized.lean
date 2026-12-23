import Quasigroup.FinestConclusion
import Quasigroup.CliffordRealization

/-! One explicit realization for every representative class. The central map from the class is retained separately from its linear image. -/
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
open Gluing Tensor.Problem.NaturalAction

variable {d l c : ℕ}
open Cut
namespace QuasiCut
variable (A : QuasiCut G p d l)

abbrev R (i : A.I) := retained (A.Q i) (p^(l^2))

theorem each (i : A.I) : (A.Q i).a ≤ d :=
  (Finset.single_le_sum (f := fun j => (A.Q j).a) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)).trans A.size

variable (room : needed c d ≤ l^2)

def model (room : needed c d ≤ l^2) (i : A.I) : Realization (A.R i) :=
  ((A.live i).realize (A.pos i) (A.each i)
    (Nat.pow_le_pow_right (Fact.out : p.Prime).pos room) (A.irr i) (A.prim i)).some

def row (i : A.I) : Cut.Section (A.Y i) (A.R i) :=
  Cut.Section.reduce (A.read i) (A.onto i)
    (isSolvable_of_comm (fun x y => Subtype.ext (mem_center_iff.mp (A.central i y.property) x.val)))

def all : Cut.Section G (∀ i, A.R i) :=
  A.cut.thenCut (Cut.Section.family A.row)

theorem price_all [Finite G] : A.all.domain.index = A.cut.domain.index := by
  haveI : Finite (∀ i, A.Y i) := Finite.of_surjective A.cut.map A.cut.onto
  haveI : ∀ i, Finite (A.Y i) := fun i =>
    Finite.of_surjective (fun x : ∀ j, A.Y j => x i) (fun y => ⟨Pi.mulSingle i y,Pi.mulSingle_eq_same ..⟩)
  rw [all,Cut.Section.multiply,Cut.Section.exact_price]
  simp only [row,Cut.Section.reduce,index_top,Finset.prod_const_one,mul_one]

theorem high (i : A.I) : l^2 < (A.Q i).a * (A.model room i).rank :=
  (Nat.pow_lt_pow_iff_right (Fact.out : p.Prime).one_lt).mp
    ((A.live i).order.trans_le (A.model room i).price)

theorem rank_lower (i : A.I) (b : ℕ) (h : b*d ≤ l^2) : b < (A.model room i).rank := by
  by_contra! e
  have t := Nat.mul_le_mul (A.each i) e
  rw [mul_comm d] at t
  exact (A.high room i).not_ge (t.trans h)

end QuasiCut

end QIso.Finest

