import Quasigroup.ClusterDistance
import Quasigroup.ClusterLower

/-! Adjoining a point outside every ball preserves the lower rank bound for all nonzero linear combinations. -/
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

def Covered (K : Type*) [Field K] [Module K Y] (A : Finset (X →+ Y))
    (B : Fin d → X →+ Y) (R : ℕ) :=
  ∀ L ∈ A, ∃ v, volume (L - combo K B v) ≤ R

omit [Fintype X] in
theorem split_sum (B : Fin d → X →+ Y) (L : X →+ Y) (a : Fin (d+1) → K) :
    combo K (Fin.cons L B) a = a 0 • L + combo K B (Fin.tail a) := by
  simp only [combo,Fintype.linearCombination_apply,Fin.sum_univ_succ,Fin.cons_zero,
    Fin.cons_succ,Fin.tail]

theorem augment (h : Strong K B R) {L : X →+ Y}
    (far : ∀ v, R < volume (L - combo K B v)) :
    Strong K (Fin.cons L B) R := by
  intro a ha
  rw [split_sum]
  by_cases hz : a 0 = 0
  · rw [hz,zero_smul,zero_add]
    apply h
    intro e
    apply ha
    funext i
    refine Fin.cases hz (fun j => ?_) i
    exact congrFun e j
  have z : a 0 • L + combo K B (Fin.tail a) =
      a 0 • (L - combo K B (-(a 0)⁻¹ • Fin.tail a)) := by
    rw [map_smul,neg_smul,sub_neg_eq_add,smul_add,smul_inv_smul₀ hz]
  rw [z,scalar hz]
  exact far _

omit [Fintype X] in
theorem first (K : Type s) [Field K] [Module K Y] (R : ℕ) :
    Strong K (Fin.elim0 : Fin 0 → X →+ Y) R := by
  intro a h
  exact (h (funext (fun i => Fin.elim0 i))).elim

theorem packing (K : Type s) [Field K] [Module K Y] (A : Finset (X →+ Y)) (r R : ℕ) :
    (∃ B : Fin r → X →+ Y, (∀ i, B i ∈ A) ∧ Strong K B R) ∨
    ∃ d < r, ∃ B : Fin d → X →+ Y, Covered K A B R := by
  induction r with
  | zero => exact Or.inl ⟨Fin.elim0,fun i => Fin.elim0 i,first K R⟩
  | succ r ih =>
    rcases ih with ⟨B,m,h⟩|⟨d,e,B,t⟩
    · by_cases z : Covered K A B R
      · exact Or.inr ⟨r,by omega,B,z⟩
      unfold Covered at z
      push_neg at z
      obtain ⟨L,u,v⟩ := z
      exact Or.inl ⟨Fin.cons L B,fun i =>
        Fin.cases (by rw [Fin.cons_zero]; exact u) (fun j => by rw [Fin.cons_succ]; exact m j) i,
        augment h v⟩
    exact Or.inr ⟨d,by omega,B,t⟩

theorem cover {p : ℕ} [Fact p.Prime] [Module (ZMod p) Y]
    (h : Excluded p A r R) : ∃ d < r, ∃ B : Fin d → X →+ Y, Covered (ZMod p) A B R :=
  (packing (ZMod p) A r R).resolve_left (fun ⟨B,m,v⟩ => h B m v)

end QIso.Cluster

