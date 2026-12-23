import Quasigroup.SweepTint

/-! The representative uses the common complement bijection of the stored partial answers. Each source generator acts trivially off the visible set. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sweep
open Short Schreier Glue Equiv Finset
universe u v w t
variable {G : Type u} [Group G] {X : Type v} {Y : Type w}
  {r : G} {L : List G} {s : State G}
open Grow
variable {α : Type u} [Fintype α] {A B : Set α}
  {P Q : Table α} {f : Perm α}
open Geometry Follow
variable {S T : Finset α} {H : Stage P} {K : Stage Q}

namespace Padding

def push (S : Finset α) : Perm ↥S →* Perm α :=
  Perm.extendDomainHom (p := (· ∈ S)) (Equiv.refl ↥S)

omit [Fintype α] in
theorem inside (p : Perm ↥S) (x : ↥S) : push S p x.val = (p x).val :=
  Perm.extendDomain_apply_image p (Equiv.refl ↥S) x

omit [Fintype α] in
theorem outside (p : Perm ↥S) (x : α) (i : x ∉ S) : push S p x = x :=
  Perm.extendDomain_apply_not_subtype p (Equiv.refl ↥S) i

variable (e : ↥S ≃ ↥T)

def raw : Perm α :=
  let h : {x : α // x ∉ S} ≃ {y : α // y ∉ T} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,Fintype.card_congr e])
  ((Equiv.sumCompl (· ∈ S)).symm.trans (Equiv.sumCongr e h)).trans (Equiv.sumCompl (· ∈ T))

theorem raw_in (x : ↥S) : raw e x.val = (e x).val := by
  change raw e ((Equiv.sumCompl (· ∈ S)) (.inl x)) = _
  simp only [raw,Equiv.trans_apply,symm_apply_apply]
  rfl

theorem covers : Covers S T (raw e) := by
  intro x
  constructor
  · intro h
    rw [raw_in e ⟨x,h⟩]
    exact (e _).property
  intro h
  obtain ⟨y,i⟩ := e.surjective ⟨_,h⟩
  have k : y.val = x := (raw e).injective ((raw_in e y).trans (congrArg Subtype.val i))
  exact k ▸ y.property

def over := pad (covers e)

theorem inside_eq (x : ↥S) : over e x.val = (e x).val :=
  (pad_in (covers e) x.property).trans (raw_in e x)

theorem off (x : α) (i : x ∉ S) : over e x = anchor S T x :=
  pad_out (covers e) i

end Padding

end QIso.Sweep

