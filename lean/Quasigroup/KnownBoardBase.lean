import Quasigroup.KnownBoardRows
import Quasigroup.SiftCombined
import Quasigroup.MatrixMeetFaithful

/-! The joint action is sifted on a disjoint union. Neither coordinate is presumed faithful on its own. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.KnownBoard
open Carry Wiring Equiv Short Schreier
universe u v w t
variable {α : Type u} {G : Type u} [Group G] {l : List Axis.{u}}
    {d z n c : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000
variable (D : Cover G (space l).T)

abbrev Domain (α : Type u) (l : List Axis.{u}) := α ⊕ Tuple (axes l)

def action (α : Type u) [MulAction G α] : MulAction D.joint (Domain α l) :=
  letI := MulAction.compHom (Tuple (axes l)) (matrices D)
  Sims.joined D.point α (Tuple (axes l))

variable (l) (V : List α)
def base : List (Domain α l) := V.map Sum.inl ++ (MatrixMeet.first (axes l)).map Sum.inr

variable {l} [MulAction G α]

theorem based (ok : Sims.Base (⊤ : Subgroup G) V) :
    letI := action D α
    Sims.Base (⊤ : Subgroup D.joint) (base l V) := by
  letI := action D α
  intro g _ h
  have x : D.point g = 1 := by
    apply ok _ (Subgroup.mem_top _)
    intro t u
    exact Sum.inl.inj (h (Sum.inl t) (List.mem_append_left _ (List.mem_map.mpr ⟨t,u,rfl⟩)))
  have y : matrices D g = 1 := by
    apply MatrixMeet.first_ok (axes l) _ (Subgroup.mem_top _)
    intro t u
    exact Sum.inr.inj (h (Sum.inr t) (List.mem_append_right _ (List.mem_map.mpr ⟨t,u,rfl⟩)))
  apply Subtype.ext
  refine Prod.ext x ?_
  exact faithful l (y.trans (map_one (rowMap l)).symm)

omit [MulAction G α] in
theorem short (r : Carry.orders l ≤ 2^d) : (base l V).length ≤ V.length + 2*d := by
  simp only [base,List.length_append,List.length_map]
  exact Nat.add_le_add_left (MatrixMeet.first_short _ ((volume l).le.trans r)) _

end QIso.KnownBoard

