import Quasigroup.ClusterRename
import Quasigroup.NumberLow

/-! Prime-field coefficient vectors commute with all allowed source-to-target changes of coordinates. -/
set_option autoImplicit false
namespace QIso.Numbering
open Finset Cluster
universe u v w i j s t
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
  {U : Type w} [AddCommGroup U] {V : Type t} [AddCommGroup V]
  {p : ℕ} [Fact (Nat.Prime p)] [Module (ZMod p) Y] [Module (ZMod p) V]
  {r n R : ℕ} (a : X ≃+ U) (b : Y ≃+ V) {B : Fin n → X →+ Y}
  {A : List (X →+ Y)} {S : Finset (U →+ V)}

def move (B : Fin n → X →+ Y) := fun i => act a b (B i)

def Corresponds (A : List (X →+ Y)) (S : Finset (U →+ V)) :=
  ∀ L, L ∈ A ↔ act a b L ∈ S

theorem combo_move (B : Fin n → X →+ Y) (c : Fin n → ZMod p) :
    act a b (combo (ZMod p) B c) = combo (ZMod p) (move a b B) c := by
  rw [combo,combo,Fintype.linearCombination_apply,Fintype.linearCombination_apply,map_sum]
  exact sum_congr rfl (fun _ _ => ZMod.map_smul _ _ _)

theorem strong_move (h : Strong (ZMod p) B R) : Strong (ZMod p) (move a b B) R := by
  intro c g
  rw [← combo_move,image_size]
  exact h c g

theorem low_goal [Fintype U] [DecidableEq V] (e : Corresponds a b A S)
    (m : ∀ i, B i ∈ A) {c : Fin n → ZMod p} {x : X}
    (j : volume (combo (ZMod p) B c) ≤ R) (z : combo (ZMod p) B c x ≠ 0) :
    b (combo (ZMod p) B c x) ∈ store S c R := by
  rw [← Cluster.square a b,combo_move]
  refine stored (fun i => (e _).mp (m i)) ?_ ?_
  · rw [← combo_move,image_size]
    exact j
  rw [← combo_move,Cluster.square]
  exact fun u => z (b.injective (u.trans (map_zero b).symm))

end QIso.Numbering

