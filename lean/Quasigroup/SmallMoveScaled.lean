import Quasigroup.SmallMoveInitial
import Quasigroup.SmallMoveReserve

/-! One projection, at the parameters used for the family. The array bound holds simultaneously for every block dimension of the supplied flag. -/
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

variable (r : Room c L d z)

include r in
theorem at_scale (mass : D.p^D.d ≤ 2^(L*d))
    (gen : groupOf S = ⊤) (all : ∀ i, i ∈ order) (law : PrimitiveInput.{u} c) :
    let l := rankCut d z
    let T := initial D A b u e order S l
    let N := 2^(2*L*d^2/z)
    groupOf T = domain D.p l D.X ∧ 2^T.length ≤ Nat.card D.X ∧
    cap D.p D.d l ≤ N ∧
    ∀ a ≤ D.d, D.p^(2*a*width a l) ≤ N := by
  have small : D.d ≤ L*d :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.pow_le_pow_left (Fact.out : D.p.Prime).two_le _).trans mass)
  obtain ⟨i,f⟩ := block_room r.twice small
  have a := initial_exact D A b u e order S gen all law i f
  exact ⟨a.1,a.2,cap_price r.first small mass,fun _ h => compact_arrays r.twice
    (h.trans small) ((Nat.pow_le_pow_right (Fact.out : D.p.Prime).pos h).trans mass) r.cube⟩

variable {I : Type u} [Fintype I] (E : I → Input G) (mass : PrimeCuts.volume E ≤ 2^(L*d))
include r mass

omit [Finite G] in
theorem product_caps :
    ∏ i, cap (E i).p (E i).d (rankCut d z) ≤ 2^(2*L*d^2/z) := by
  let k := exponent (L*d) (rankCut d z)
  calc
    _ ≤ (PrimeCuts.volume E)^k := by
      rw [PrimeCuts.volume,←Finset.prod_pow]
      apply Finset.prod_le_prod'
      intro i _
      have e := Nat.add_le_add_right (log_monotone (dimension mass i)) (rankCut d z+6)
      rw [cap, Nat.mul_comm _ (E i).d,pow_mul]
      exact Nat.pow_le_pow_right (Nat.pow_pos (Fact.out : (E i).p.Prime).pos) e
    _ ≤ (2^(L*d))^k := Nat.pow_le_pow_left mass _
    _ ≤ _ := by
      rw [←pow_mul,Nat.mul_comm _ k]
      exact Nat.pow_le_pow_right (by decide) r.first.exponent_price

end QIso.SmallMove

