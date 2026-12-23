import Quasigroup.ClusterComponents
import Quasigroup.ClusterSum

/-! The edge bound is used on center differences in the coefficient space. Taking their span bounds all endpoints simultaneously. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cluster
open Finset
universe u v w t s i j
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
  [Fintype X]
variable {K : Type s} [Field K] [Module K Y] {R d r : ℕ} {A : Finset (X →+ Y)}
  {B : Fin d → X →+ Y}
variable {v : A → Fin d → K} (near : ∀ f : A, volume (f.val - combo K B (v f)) ≤ R)
include near

theorem clique {f g : A} (e : v f = v g) : linked R f g := by
  apply Relation.EqvGen.rel
  apply (triangle _ (combo K B (v f)) _).trans
  rw [symm (combo K B (v f)),sq]
  exact Nat.mul_le_mul (near f) (by rw [e]; exact near g)

theorem edge {f g : A} (h : volume (f.val - g.val) ≤ R^2) :
    volume (combo K B (v f - v g)) ≤ R^4 := by
  rw [map_sub]
  calc
    _ ≤ _ := triangle _ f.val _
    _ ≤ R * (R^2 * R) := Nat.mul_le_mul (by rw [symm]; exact near _)
      ((triangle _ g.val _).trans (Nat.mul_le_mul h (near _)))
    _ = _ := by ring

theorem chain {f g : A} (h : linked R f g) :
    v f - v g ∈ Submodule.span K {a | volume (combo K B a) ≤ R^4} := by
  let P := Submodule.span K {a | volume (combo K B a) ≤ R^4}
  induction h with
  | rel x y h => exact Submodule.subset_span (edge near h)
  | refl x => rw [sub_self]; exact P.zero_mem
  | symm x y h ih => simpa only [neg_sub] using P.neg_mem ih
  | trans x y z h i hx hy => simpa only [sub_add_sub_cancel] using P.add_mem hx hy

theorem diameter [Fintype K] (pos : 0 < R) {f g : A} (h : linked R f g) :
    volume (f.val - g.val) ≤ R^(4*d+2) := by
  have k : volume (combo K B (v f - v g)) ≤ (R^4)^d :=
    span_bound _ (Nat.pow_pos pos) (fun _ hv => hv) (chain near h)
  rw [map_sub] at k
  calc
    _ ≤ _ := triangle _ (combo K B (v f)) _
    _ ≤ R*((R^4)^d*R) := Nat.mul_le_mul (near _)
      ((triangle _ (combo K B (v g)) _).trans
        (Nat.mul_le_mul k (by rw [symm]; exact near _)))
    _ = _ := by rw [pow_add,pow_mul]; ring

end QIso.Cluster

