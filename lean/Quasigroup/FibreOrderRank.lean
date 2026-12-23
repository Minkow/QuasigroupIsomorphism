import Quasigroup.OutlineAssemble

/-! Match equal-length lists by rank. The implementation needs only the supplied enumerations, equality, and linear scans. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreOrder
open Geometry Glue Equiv Outline
universe u v w t
variable {α β γ V W Y : Type u} [Fintype α] [Fintype β] [Fintype γ]
  {P : Table α} {Q : Table β} {R : Table γ}

def order {T : Type u} [DecidableEq T] (L : List T) (nd : L.Nodup)
    (all : ∀ t, t ∈ L) : T ≃ Fin L.length where
  toFun x := ⟨L.idxOf x,List.idxOf_lt_length_iff.mpr (all x)⟩
  invFun i := L.get i
  left_inv _ := List.getElem_idxOf _
  right_inv i := Fin.ext (List.get_idxOf nd i)

def listing (T : Type u) [Fintype T] := (Finset.univ : Finset T).toList
def serial (T : Type u) [Fintype T] : T ≃ Fin (listing T).length :=
  order (listing T) (Finset.nodup_toList _) (fun _ => by simp [listing])

theorem length (T : Type u) [Fintype T] : (listing T).length = Nat.card T := by
  simp [listing,Nat.card_eq_fintype_card]

def rank (T : Type u) [Fintype T] (x : T) := (listing T).idxOf x

def pair (h : Nat.card α = Nat.card β) : α ≃ β :=
  (serial α).trans ((finCongr ((length α).trans (h.trans (length β).symm))).trans
    (serial β).symm)

theorem position (h : Nat.card α = Nat.card β) (x : α) :
    rank β (pair h x) = rank α x := by
  unfold pair
  rw [trans_apply,trans_apply]
  exact List.get_idxOf (Finset.nodup_toList _) _
end QIso.FibreOrder

