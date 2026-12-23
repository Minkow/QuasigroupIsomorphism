import Quasigroup.SignedTurn

/-! Explicit motion of the opposite rows. The same two columns can be
used to test both halves, even with a nontrivial field involution. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}
local notation "End" => AddMonoid.End

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]

open Moving
variable {g r : G} {H D : Subgroup G}

theorem on_row (s : Shape K) (d : Side) (ij : i ≠ j) (v : V I K) :
    row (opp d) i (turn s d i j v) = row (opp d) i v + row (opp d) j v := by
  rw [reversed,prod_apply,step_miss _ _ ij,step_hit,one_mul]

theorem other_row (s : Shape K) (d : Side) (ij : i ≠ j) (v : V I K) :
    row (opp d) j (turn s d i j v) = -row (opp d) i v := by
  rw [reversed,prod_apply,step_hit,step_hit,step_miss _ _ ij.symm,one_mul,neg_one_mul]
  abel

theorem row_rel (s : Shape K) (d : Side) (ij : i ≠ j) (v : V I K) :
    row (opp d) i (turn s d i j (turn s d i j v)) + row (opp d) i v =
      row (opp d) i (turn s d i j v) := by
  rw [on_row _ _ ij,other_row _ _ ij]
  abel

theorem twin_rel (s : Shape K) (d : Side) (ij : i ≠ j) (v : V I K) :
    twin s d i (turn s d i j (turn s d i j v)) + twin s d i v =
      twin s d i (turn s d i j v) := by
  change sign s d * row (opp d) i (turn s d i j (turn s d i j v)) +
    sign s d * row (opp d) i v = sign s d * row (opp d) i (turn s d i j v)
  rw [←mul_add,row_rel _ _ ij]

theorem adapted_turn (eq : acts (V I K) g = turn s d i j) (ij : i ≠ j) :
    Adapted K d i j g := by
  constructor
  · rintro _ ⟨x,y,rfl⟩
    change acts (V I K) g _ ∈ _
    rw [eq,map_add,on_column _ _ ij,next_column _ _ ij]
    exact (plane _ _ _ _).add_mem ((plane _ _ _ _).neg_mem (in_second ..))
      ((plane _ _ _ _).add_mem (in_second ..) (in_first ..))
  intro x m
  change acts (V I K) g _ ∈ _
  have a : row (opp d) i x = 0 := m.1
  have b : row (opp d) j x = 0 := m.2
  rw [eq,wall,AddSubgroup.mem_inf,AddMonoidHom.mem_ker,AddMonoidHom.mem_ker]
  exact ⟨by rw [on_row _ _ ij,a,b,zero_add],by rw [other_row _ _ ij,a,neg_zero]⟩


end QIso.Signed
