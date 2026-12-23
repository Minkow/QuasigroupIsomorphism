import Quasigroup.InsideList
import Quasigroup.SignedRootList

/-! Start the intersection with the Cartesian product of the two input cosets. Only the initial generator lists are independent. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.MatrixMeet
open Short Schreier Glue
universe u v w z
variable {G : Type u} [Group G] {H : Type v} [Group H]

def together (S : List G) (L : List H) :=
  S.map (MonoidHom.inl G H) ++ L.map (MonoidHom.inr G H)

theorem generators (S : List G) (L : List H) :
    groupOf (together S L) = (groupOf S).prod (groupOf L) := by
  rw [together,Signed.joined_lists,Sims.project,Sims.project]
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rintro _ ⟨g,hg,rfl⟩
      exact ⟨hg,Subgroup.one_mem _⟩
    rintro _ ⟨g,hg,rfl⟩
    exact ⟨Subgroup.one_mem _,hg⟩
  rintro ⟨g,h⟩ ⟨hg,hh⟩
  have a : (g,(1:H)) ∈ (groupOf S).map (MonoidHom.inl G H) := ⟨_,hg,rfl⟩
  have b : ((1:G),h) ∈ (groupOf L).map (MonoidHom.inr G H) := ⟨_,hh,rfl⟩
  have t := ((groupOf S).map (MonoidHom.inl G H) ⊔
    (groupOf L).map (MonoidHom.inr G H)).mul_mem (Subgroup.mem_sup_left a) (Subgroup.mem_sup_right b)
  simpa using t

def rectangle : State G → State H → State (G × H)
  | some (a,S),some (b,L) => some ((a,b),together S L)
  | _,_ => none

theorem rectangle_iff (s : State G) (t : State H) (g : G × H) :
    (reply (rectangle s t)).denotes g ↔ (reply s).denotes g.1 ∧ (reply t).denotes g.2 := by
  match s,t with
  | none,_ => exact ⟨False.elim,And.left⟩
  | some _,none => exact ⟨False.elim,And.right⟩
  | some (a,S),some (b,L) =>
    change (a,b)⁻¹ * g ∈ groupOf (together S L) ↔ _
    rw [generators]
    rfl

end QIso.MatrixMeet

