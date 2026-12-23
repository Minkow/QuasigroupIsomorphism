import Quasigroup.NameRoundsParameters

/-! The final check uses three sorts of positions. One natural number and three bits suffice for the common palette. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameRounds
open Equiv Short Schreier Glue Geometry Outline NameLift
universe u v w t
variable {α β V W : Type u} [Fintype α] [Fintype β] {P : Table α} {Q : Table β}
  {A : Profile P V} {B : Profile Q W} {j n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 260000

abbrev Board (I V : Type u) := (I × I × I) ⊕ (I × V) ⊕ (V × V)
abbrev Ink := ℕ × Bool × Bool × Bool

def color (A : Profile P V) : Board A.Names V → Ink
  | .inl (i,j,k) =>
    (0,decide (A.edge .product i j k),decide (A.edge .first i j k),decide (A.edge .second i j k))
  | .inr (.inl (i,a)) =>
    (Nat.card (A.Fibre i),decide (i = A.zero),decide (A.token i a),false)
  | .inr (.inr (a,b)) => (0,decide (A.flag a),decide (A.tie a b),false)

def comparison {I J : Type u} (d : I ≃ J) (g : V ≃ W) :
    Board I V ≃ Board J W :=
  sumCongr (prodCongr d (prodCongr d d))
    (sumCongr (prodCongr d g) (prodCongr g g))

variable {d : A.Names ≃ B.Names} {g : V ≃ W}

theorem triple (i j k : A.Names) :
    color A (.inl (i,j,k)) = color B (comparison d g (.inl (i,j,k))) ↔
      ∀ op, A.edge op i j k ↔ B.edge op (d i) (d j) (d k) := by
  change _ = color B (.inl (d i,d j,d k)) ↔ _
  simp only [color,Prod.mk.injEq,decide_eq_decide,true_and]
  constructor
  · rintro ⟨p,q,u⟩ op
    cases op
    · exact p
    · exact q
    · exact u
  exact fun h => ⟨h _,h _,h _⟩

theorem token (i : A.Names) (a : V) :
    color A (.inr (.inl (i,a))) = color B (comparison d g (.inr (.inl (i,a)))) ↔
      Nat.card (A.Fibre i) = Nat.card (B.Fibre (d i)) ∧
      (i = A.zero ↔ d i = B.zero) ∧ (A.token i a ↔ B.token (d i) (g a)) := by
  change _ = color B (.inr (.inl (d i,g a))) ↔ _
  simp [color]

theorem line (a b : V) :
    color A (.inr (.inr (a,b))) = color B (comparison d g (.inr (.inr (a,b)))) ↔
      (A.flag a ↔ B.flag (g a)) ∧ (A.tie a b ↔ B.tie (g a) (g b)) := by
  change _ = color B (.inr (.inr (g a,g b))) ↔ _
  simp [color]

end QIso.NameRounds

