import Quasigroup.OrbitProjection
import Quasigroup.CrossChief
import Quasigroup.LinearBlocks

/-! The coordinates of a permuted internal direct sum give a
DirectBlocks witness for the underlying multiplicative group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble.Linear
open Subgroup Factors Cross
universe u
variable {E : Type u} [CommGroup E] {H : Subgroup (MulAut E)}

abbrev underlying (H : Subgroup (MulAut E)) := additive H.subtype

theorem underlying_faith (H : Subgroup (MulAut E)) :
    Function.Injective (underlying H) := by
  intro x y e
  apply Subtype.ext
  apply MulEquiv.ext
  intro z
  exact congrArg (fun f : (AddMonoid.End (Additive E))ˣ => (f.val (Additive.ofMul z)).toMul) e

variable [Finite E] {U : AddSubgroup (Additive E)}

def OrbitSum.blocks (s : OrbitSum (underlying H) U) : DirectBlocks H where
  I := Family (underlying H) U
  many := Fintype.one_lt_card_iff_nontrivial.mp s.many
  V i := Multiplicative ↥(Family.slot i)
  positive i := by haveI := s.positive_slot i; infer_instance
  rep := ((MulEquiv.multiplicativeAdditive E).symm.trans
    (AddEquiv.toMultiplicative s.parts)).trans (MulEquiv.piMultiplicative _)
  perm := MulAction.toPermHom H _
  tracks g i x y h := by
    have eq : s.proj i (Additive.ofMul x) = s.proj i (Additive.ofMul y) :=
      Multiplicative.ofAdd.injective h
    apply congrArg Multiplicative.ofAdd
    apply Subtype.ext
    exact (s.translate g (Additive.ofMul x) i).trans
      ((congrArg (fun a : ↥(Family.slot i) => act (underlying H) g a.val) eq).trans
        (s.translate g (Additive.ofMul y) i).symm)

theorem primitive_unsplit (irr : Irreducible H) (prim : IsEmpty (DirectBlocks H)) :
    ¬ Breaks (underlying H) := by
  rintro (⟨U,h⟩|⟨U,h⟩)
  · let V := Subgroup.toAddSubgroup.symm U
    have st : Factors.Stable H V := fun g x m => h.stable g (Additive.ofMul x) m
    rcases irr _ st with z|z
    · apply h.positive
      rw [←Subgroup.toAddSubgroup.apply_symm_apply U]
      exact (congrArg Subgroup.toAddSubgroup z).trans Subgroup.toAddSubgroup.map_bot
    apply h.proper
    rw [←Subgroup.toAddSubgroup.apply_symm_apply U]
    exact (congrArg Subgroup.toAddSubgroup z).trans Subgroup.toAddSubgroup.map_top
  exact prim.false h.blocks

end QIso.Soluble.Linear
