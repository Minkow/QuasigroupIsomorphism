import Quasigroup.SmallMoveDomain
import Quasigroup.SmallMoveQuotient

/-! Specialization to a faithful prime-field projection and a composition series. The degree is twice the original vector space size. The choice of flag and layouts is outside the executable machine. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SmallMove
open Module Subgroup Tensor Tensor.Problem Clifford Finest Short
universe u
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
  {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000

open PrimeCuts
variable [Finite G] (D : Input G) (A : Series D.p D.X D.V)
    (b : D.Basis) (u : (quotient A).Basis)
    (e : ∀ i, Module.Basis (Fin (A.blocks.Q i).a) (ZMod D.p) (A.blocks.Q i).X)
    (order : List (Labels A.piece)) (S : List D.X)
    {c d l z L M : ℕ}

theorem flag_points (i : Labels A.piece) (w : A.W) :
    A.blocks.act w i = i ↔ w ∈ A.blocks.stab i :=
  system_points _ A.joint_faith i w

omit [Finite G] in
theorem flag_degree :
    Nat.card (quotient A).V + Nat.card D.V ≤ 2*D.p^D.d := by
  rw [(quotient A).size,quotient_dim,D.size,two_mul]
  exact le_rfl

omit [Finite G] in
theorem bit_bound : Nat.card D.X ≤ 2^(costLog D.p*D.d^2) := by
  apply D.order.trans
  rw [←pow_mul,←sq, pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_log2_self.le) _

local instance flagAct : MulAction A.W (quotient A).V :=
  inferInstanceAs (MulAction (quotient A).X (quotient A).V)

def initial (l : ℕ) :=
  machine A.blocks ((quotient A).vectors u) (D.vectors b) (2*D.p^D.d)
    S A.changeGroup (flag_points D A) order (fun i => (A.blocks.Q i).a)
    (fun i j => e i j) D.d l (costLog D.p*D.d^2)

theorem initial_exact (gen : groupOf S = ⊤) (all : ∀ i, i ∈ order)
    (law : PrimitiveInput.{u} c) (cheap : needed c D.d ≤ l^2/2) (large : 8*D.d ≤ l^2/2) :
    let T := initial D A b u e order S l
    groupOf T = domain D.p l D.X ∧ 2^T.length ≤ Nat.card D.X := by
  exact computed_domain A.blocks ((quotient A).vectors u) (D.vectors b)
    (2*D.p^D.d) S A.changeGroup (flag_points D A) order e gen A.full
    (D.base_of_basis b) ((quotient A).base_of_basis u) (flag_degree D A)
    A.total.le all (law D.p) cheap large (bit_bound D) (A.kernel_eq D.faithful)

end QIso.SmallMove

