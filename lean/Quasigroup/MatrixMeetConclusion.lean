import Quasigroup.MatrixMeetIntersection

/-! In the nonempty case the source group is exactly the intersection of the two original source groups. A negative state excludes every witness. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.MatrixMeet
open Short Schreier Glue
universe u v w z
variable {G : Type u} [Group G] {H : Type v} [Group H]

theorem no_iff {P : G → Prop} {s : State G} (ok : (reply s).Correct P) :
    s = none ↔ ¬∃ g, P g := by
  cases s with
  | none => exact iff_of_true rfl (Reply.rejected.mp ok)
  | some q => exact iff_of_false (by simp) (fun f => f ⟨_,Reply.contains ok⟩)

theorem translate {x r : G} {L : List G} (h : (reply (some (x,L))).denotes r) (g : G) :
    (reply (some (x,L))).denotes (r*g) ↔ g ∈ groupOf L := by
  change x⁻¹*r ∈ groupOf L at h
  change x⁻¹*(r*g) ∈ groupOf L ↔ _
  rw [←mul_assoc]
  refine ⟨fun k => ?_,(groupOf L).mul_mem h⟩
  simpa only [inv_mul_cancel_left] using (groupOf L).mul_mem ((groupOf L).inv_mem h) k

open Carry Wiring
variable {I : Type v} [Fintype I] (A : I → Axis.{u}) (T : ∀ i, Solver (A i)) {d : ℕ}

theorem rejection (s t : State (Changes A)) :
    intersect A T s t = none ↔ ¬∃ g, (reply s).denotes g ∧ (reply t).denotes g :=
  no_iff (correct A T s t)

theorem success (v : Nat.card (Tuple A) ≤ 2^d) {a b u : Changes A}
    {R S L : List (Changes A)} (e : intersect A T (some (a,R)) (some (b,S)) = some (u,L)) :
    u ∈ coset a (groupOf R) ∧ u ∈ coset b (groupOf S) ∧
    L.length ≤ d^2 ∧ groupOf L = groupOf R ⊓ groupOf S := by
  have h := correct A T (some (a,R)) (some (b,S))
  rw [e] at h
  obtain ⟨x,y⟩ := Reply.contains h
  refine ⟨x,y,short _ _ _ _ v e,?_⟩
  ext g
  have m := h (u*g)
  dsimp only at m
  rw [translate x,translate y] at m
  change _ ↔ u⁻¹ * (u*g) ∈ groupOf L at m
  rw [inv_mul_cancel_left] at m
  exact m.symm

end QIso.MatrixMeet

