import Quasigroup.ClusterArray
import Mathlib.Algebra.Field.ZMod

/-! Lift coefficients as integers on the mixed domain. They become field elements only after applying an output map. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cluster
open Finset
universe u v w t s i j
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
variable {I : Type w} [Fintype I] {J : Type t} [Fintype J]
  {p : ℕ} [Fact p.Prime] [Module (ZMod p) Y]
  {B : I → X →+ Y} {R : ℕ}

def box (x : J → X) (u : J → ZMod p) := ∑ j, (u j).val • x j

theorem box_apply (L : X →+ Y) (x : J → X) (u : J → ZMod p) :
    L (box x u) = ∑ j, u j • L (x j) := by
  rw [box,map_sum]
  exact sum_congr rfl fun j _ => by
    rw [map_nsmul,← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_zmod_val]

def total (B : I → X →+ Y) (x : J → X) (a : I → X) (c : I → Y)
    (z : I → J → ZMod p) := ∑ i, (B i (a i + box x (z i)) + c i)

theorem subtract (B : I → X →+ Y) (x : J → X) (a : I → X) (c : I → Y)
    (z v : I → J → ZMod p) :
    total B x a c z - total B x a c v =
      test B (fun j i => z i j - v i j) x := by
  change _ = ∑ j, combo (ZMod p) B (fun i => z i j - v i j) (x j)
  simp only [total,← sum_sub_distrib,add_sub_add_right_eq_sub,map_add,
    add_sub_add_left_eq_sub,box_apply,evaluate,sub_smul]
  rw [sum_comm]

def Detects (p : ℕ) [Fact p.Prime] [Module (ZMod p) Y] (B : I → X →+ Y) (x : J → X) :=
  ∀ a : I → X, ∀ c : I → Y, Function.Injective
    (total (p := p) B x a c)

theorem independent [Fintype X] (large : Strong (ZMod p) B R)
    (room : p^(Fintype.card I * Fintype.card J) ≤ R) :
    ∃ x : J → X, Detects p B x := by
  obtain ⟨x,h⟩ := rows (J := J) large (by rw [ZMod.card]; exact room)
  refine ⟨x,fun a c z v eq => ?_⟩
  have e := h _ ((subtract B x a c z v).symm.trans (sub_eq_zero.mpr eq))
  funext i j
  exact sub_eq_zero.mp (congrFun (congrFun e j) i)

end QIso.Cluster

