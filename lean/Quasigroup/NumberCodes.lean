import Quasigroup.NumberRealized
import Quasigroup.NumberBasis

/-! Checking all the coefficient labels preserves sublist membership as well as the full basis. The target basis is used only after its image is proposed. -/
set_option autoImplicit false
namespace QIso.Numbering
open Finset Cluster
universe u v w i j s t
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
  {U : Type w} [AddCommGroup U] {V : Type t} [AddCommGroup V]
  {p : ℕ} [Fact (Nat.Prime p)] [Module (ZMod p) Y] [Module (ZMod p) V]
  {r n R : ℕ} (a : X ≃+ U) (b : Y ≃+ V) {B : Fin n → X →+ Y}
  {A : List (X →+ Y)} {S : Finset (U →+ V)}
attribute [local instance] Interpolate.homEq
variable [Fintype X] [Fintype U] [DecidableEq Y] [DecidableEq V]

omit [Fintype X] [DecidableEq Y] in
theorem basis_goal (e : Corresponds a b A S)
    (m : ∀ i, B i ∈ A) (h : Strong (ZMod p) B R)
    (s : ∀ L ∈ A, ∃ v, L = combo (ZMod p) B v) :
    move a b B ∈ bases (ZMod p) R S n :=
  bases_iff.mpr ⟨fun i => (e _).mp (m i),strong_move a b h,span_goal a b e s⟩

theorem labeled {F : Finset (X →+ Y)} {G : Finset (U →+ V)}
    (e : Paired a b F G) (B : Fin n → X →+ Y) :
    labels (ZMod p) B F = labels (ZMod p) (move a b B) G := by
  ext c
  rw [names,names,e _,combo_move]

theorem from_labels {F : Finset (X →+ Y)} {G : Finset (U →+ V)}
    (s : ∀ L ∈ F, ∃ v, L = combo (ZMod p) B v)
    (t : ∀ M ∈ G, ∃ v, M = combo (ZMod p) (move a b B) v)
    (c : labels (ZMod p) B F = labels (ZMod p) (move a b B) G) :
    Paired a b F G := by
  intro L
  constructor
  · intro k
    obtain ⟨v,rfl⟩ := s L k
    rw [combo_move,← names,← c,names]
    exact k
  intro k
  obtain ⟨v,e⟩ := t _ k
  rw [← combo_move] at e
  have j := (act a b).injective e
  rw [j,← names,c,names,← combo_move,← e]
  exact k

def compatible (K : Type s) [Field K] [Fintype K] [DecidableEq K]
    [Module K Y] [Module K V] {I : Type i} [Fintype I]
    (B : Fin n → X →+ Y) (C : Fin n → U →+ V)
    (F : I → Finset (X →+ Y)) (G : I → Finset (U →+ V)) :=
  decide (∀ i, labels K B (F i) = labels K C (G i))

theorem accepts {I : Type i} [Fintype I] {F : I → Finset (X →+ Y)}
    {G : I → Finset (U →+ V)} (h : ∀ i, Paired a b (F i) (G i)) :
    compatible (ZMod p) B (move a b B) F G = true :=
  decide_eq_true (fun i => labeled a b (h i) B)

end QIso.Numbering

