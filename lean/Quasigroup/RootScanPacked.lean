import Quasigroup.RootScanPerm

/-! A permutation group with materialized products. Sifting can build long words, so a product must not leave two unbounded evaluation chains pending for later queries. -/
set_option autoImplicit false
namespace QIso.RootScan
open CyclicScan Short Module FlagScan Schreier
universe u v w
open CyclicField FormScan
variable {A : Type v} (L : Deck A)

structure Packed (L : Deck A) where
  perm : Equiv.Perm A

namespace Packed
variable {L}

theorem inj : Function.Injective (perm (L := L)) := by
  rintro ⟨a⟩ ⟨b⟩ h
  exact congrArg (@Packed.mk A L) h

@[noinline] def product (x y : Packed L) : Packed L :=
  let e := x.perm * y.perm
  let a := L.cache (Y := fun _ => A) e
  let b := L.cache (Y := fun _ => A) e.symm
  ⟨⟨a.get,b.get,by rw [Deck.cache_eq,Deck.cache_eq]; exact e.left_inv,
    by rw [Deck.cache_eq,Deck.cache_eq]; exact e.right_inv⟩⟩

theorem entry (x y : Packed L) :
    (product x y).perm = x.perm * y.perm := by
  apply Equiv.ext
  intro a
  simp only [product,Equiv.coe_fn_mk,Deck.cache_eq]

instance : Group (Packed L) where
  one := ⟨1⟩
  mul := product
  inv x := ⟨x.perm⁻¹⟩
  one_mul x := inj ((entry ⟨1⟩ x).trans (one_mul _))
  mul_one x := inj ((entry x ⟨1⟩).trans (mul_one _))
  mul_assoc x y z := inj (by
    change (product (product x y) z).perm = (product x (product y z)).perm
    rw [entry,entry,entry,entry,mul_assoc])
  inv_mul_cancel x := inj ((entry ⟨x.perm⁻¹⟩ x).trans (inv_mul_cancel _))

variable (L)
def pack : Equiv.Perm A ≃* Packed L where
  toFun := Packed.mk
  invFun := perm
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := inj (entry ⟨x⟩ ⟨y⟩).symm

instance act : MulAction (Packed L) A :=
  MulAction.compHom A (pack L).symm.toMonoidHom

theorem base : Sims.Base (⊤ : Subgroup (Packed L)) L.entries :=
  fun _ _ t => inj (Equiv.ext fun y => t y (L.all _))

end Packed

end QIso.RootScan

