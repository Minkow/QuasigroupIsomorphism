import Quasigroup.JointOutput
import Quasigroup.PointTransfer

/-! The preliminary data on a joint extension. Its table comparisons use triples of batch names, with no point isomorphism as input. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Outline
open Geometry Glue Finset Equiv
universe u v w t
variable {α β γ V W Y : Type u} [Fintype α] [Fintype β] [Fintype γ]
  {P : Table α} {Q : Table β} {R : Table γ}

structure Profile (P : Table α) (V : Type u) where
  H : Stage P
  E : Setoid α
  locked : Permanent ↑H.S E
  pos : α → Set V
  flag : V → Prop
  tie : V → V → Prop
  colors : ∀ x y, E x y ↔ (x ∈ H.S ↔ y ∈ H.S) ∧ pos x = pos y

namespace Profile
variable (A : Profile P V)

abbrev part := Family.form A.H A.E A.locked
abbrev Names := A.part.Names
abbrev name := A.part.label
abbrev zero := A.part.zero
abbrev Fibre (i : A.Names) := Batch A.name i
abbrev Root := A.Fibre A.zero

def token (i : A.Names) (a : V) := ∃ x, A.name x = i ∧ a ∈ A.pos x

def edge (op : Slot) (i j k : A.Names) := ∃ x y,
  A.name x = i ∧ A.name y = j ∧ A.name (Slot.eval P op x y) = k

theorem name_zero (x : α) : A.name x = A.zero ↔ x ∈ A.H.S := A.part.at_zero x

theorem name_pos {x y : α} (d : A.name x = A.name y) : A.pos x = A.pos y :=
  ((A.colors x y).mp (finer P _ A.E _ ((A.part.eq_name _ _).mp d))).2

theorem token_iff (x : α) (a : V) : A.token (A.name x) a ↔ a ∈ A.pos x :=
  ⟨by rintro ⟨y,e,h⟩; exact A.name_pos e ▸ h, fun h => ⟨x,rfl,h⟩⟩

theorem locate (op : Slot) (i j : A.Names) (x : α) (m : x ∉ A.H.S)
    (t : A.edge op i j (A.name x)) :
    ∃ y z, A.name y = i ∧ A.name z = j ∧ Slot.eval P op y z = x := by
  obtain ⟨a,b,rfl,rfl,h⟩ := t
  have u : Slot.eval P op a b ∉ A.H.S :=
    fun w => m ((A.name_zero x).mp (h.symm.trans ((A.name_zero _).mpr w)))
  obtain ⟨y,z,f,g,q⟩ := A.part.uniform op a b x u ((A.part.eq_name _ _).mp h)
  exact ⟨y,z,(A.part.eq_name _ _).mpr f,(A.part.eq_name _ _).mpr g,q⟩

end Profile

end QIso.Outline

