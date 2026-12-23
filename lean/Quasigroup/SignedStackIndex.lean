import Quasigroup.SignedBlockProjections
import Quasigroup.SignedIndexKey

/-! Charge the two component cosets once. Only lifting compatible
pairs is needed, even if the ambient group is a proper subdirect product. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Module Congruence Congruence.Pairing
universe u v w t l r m i j
variable {k : Type u} [Field k]
  {X : Type v} [AddCommGroup X] [Module k X]
  {Y : Type w} [AddCommGroup Y] [Module k Y]
  {δ : Type i} {ε : Type j}

variable {D : Static k X δ} {E : Static k Y ε}
namespace Stacked
variable (g : Stacked D E)

variable (U : Subgroup (End k X)ˣ) (W : Subgroup (End k Y)ˣ)
  (L : Subgroup (End k (X × Y))ˣ)

def key (a : Stacked D E) :
    (D.group ⧸ U.subgroupOf D.group) × (E.group ⧸ W.subgroupOf E.group) :=
  ((⟨a.fstUnit,a.fst_mem⟩ : D.group),(⟨a.sndUnit,a.snd_mem⟩ : E.group))

theorem index [Finite (End k X)ˣ] [Finite (End k Y)ˣ]
    (lift : ∀ a : Stacked D E, firstHom D E a ∈ U → secondHom D E a ∈ W → a.val ∈ L) :
    L.relIndex (stack D E).group ≤ U.relIndex D.group * W.relIndex E.group := by
  have t := left_index L (stack D E).group (key U W (D := D) (E := E))
  have m : ∀ a b : Stacked D E, key U W a = key U W b → a.val⁻¹*b.val ∈ L := by
    intro a b e
    apply lift (a⁻¹*b)
    · rw [map_mul,map_inv]
      let c : D.group := ⟨a.fstUnit,a.fst_mem⟩
      let d : D.group := ⟨b.fstUnit,b.fst_mem⟩
      exact show c⁻¹*d ∈ U.subgroupOf D.group from QuotientGroup.eq.mp (congrArg Prod.fst e)
    rw [map_mul,map_inv]
    let c : E.group := ⟨a.sndUnit,a.snd_mem⟩
    let d : E.group := ⟨b.sndUnit,b.snd_mem⟩
    exact show c⁻¹*d ∈ W.subgroupOf E.group from QuotientGroup.eq.mp (congrArg Prod.snd e)
  exact (t m).trans_eq (Nat.card_prod _ _)

end Stacked

end QIso.Signed
