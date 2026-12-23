import Quasigroup.NumberAction
import Quasigroup.NumberTuples

/-! Every admissible transport sends the evaluated vector list into the same target list, even if the target scan would pick another tuple. -/
set_option autoImplicit false
namespace QIso.Numbering
open Finset Cluster
universe u v w i j s t
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
  {U : Type w} [AddCommGroup U] {V : Type t} [AddCommGroup V]
  {p : ℕ} [Fact (Nat.Prime p)] [Module (ZMod p) Y] [Module (ZMod p) V]
  {r n R : ℕ} (a : X ≃+ U) (b : Y ≃+ V) {B : Fin n → X →+ Y}
  {A : List (X →+ Y)} {S : Finset (U →+ V)}

theorem eval_move {v : Fin n → Y} (h : LinearIndependent (ZMod p) v) :
    LinearIndependent (ZMod p) (b ∘ v) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c e i
  apply Fintype.linearIndependent_iff.mp h c _ i
  apply b.injective
  rw [map_zero,map_sum]
  simp only [ZMod.map_smul]
  exact e

theorem long_goal [Fintype U] [DecidableEq V] (e : Corresponds a b A S)
    (m : ∀ i, B i ∈ A) {x : X}
    (h : LinearIndependent (ZMod p) (evals B x)) :
    b ∘ evals B x ∈ candidates (ZMod p) S n := by
  rw [offered]
  exact ⟨eval_move b h,a x,move a b B,fun i => (e _).mp (m i),
    funext fun i => Cluster.square a b _ x⟩

theorem span_goal (e : Corresponds a b A S)
    (h : ∀ L ∈ A, ∃ v, L = combo (ZMod p) B v) :
    ∀ N ∈ S, ∃ c, N = combo (ZMod p) (move a b B) c := by
  intro N k
  obtain ⟨L,rfl⟩ := (act a b).surjective N
  obtain ⟨v,rfl⟩ := h L ((e L).mpr k)
  exact ⟨v,combo_move a b B v⟩

end QIso.Numbering

