import Quasigroup.FibreActionCut

/-! The lower call keeps the quotient answer on a restricted base. Its auxiliary labels can be reused without storing a second family of tuples. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreAction
open Glue Active Equiv
universe u
variable {G H Z : Type u} [Group G] [Group H] [Group Z]
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 19000
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C : Family.Call V a b O}
namespace Display
variable (A : Display C) (m : C.Ready) (f : C.A.Full)
def bottom (r : C.H) (h : (A.cut m f).top.ok ((A.cut m f).q r)) :
    Display ((A.cut m f).bottom r h) where
  base := (A.top m f).full.pull ((A.cut m f).L.result C.B).subtype
  aux := A.aux.pull ((A.cut m f).L.preimage C.B).subtype
  based g e := Subtype.ext ((A.top m f).faithful g.val e)
  detects i := by
    obtain ⟨y,t⟩ := A.detects i
    refine ⟨y,fun x => (t (product (incl C.K) x)).trans ?_⟩
    exact ⟨fun h => Subtype.ext h,
      fun h => congrArg (fun z : lower C.K i => z.val) h⟩

theorem degree : A.full.degree = A.base.degree + A.aux.degree :=
  Board.degree_join _ _ _

theorem upper_degree : (A.top m f).aux.degree ≤ A.aux.degree := by
  exact size A.aux C.D.denominator

theorem lower_degree (r : C.H) (h : (A.cut m f).top.ok ((A.cut m f).q r)) :
    (A.bottom m f r h).base.degree ≤ A.base.degree + A.aux.degree := by
  change (A.top m f).full.degree ≤ _
  rw [degree]
  exact Nat.add_le_add_left (A.upper_degree m f) _
end Display
end QIso.FibreAction

