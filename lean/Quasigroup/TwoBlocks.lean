import Quasigroup.Commutant
import Mathlib.LinearAlgebra.Prod

/-! Simultaneous intertwiners as conjugacies of two idempotents in
a commutant. The two blocks use the same underlying vector space. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence.Block
open Module
universe u v w
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V] {ι : Type w}
    (X Y : ι → End k V)

def algebra : Subring (End k (V × V)) :=
  Subring.centralizer (Set.range fun i => (X i).prodMap (Y i))

theorem belongs (T : End k (V × V)) :
    T ∈ algebra X Y ↔ ∀ i, (X i).prodMap (Y i) * T = T * (X i).prodMap (Y i) := by
  rw [algebra,Subring.mem_centralizer_iff]
  exact ⟨fun h i => h _ (Set.mem_range_self i),by rintro h _ ⟨i,rfl⟩; exact h i⟩

def first : algebra X Y :=
  ⟨LinearMap.prodMap 1 0,(belongs _ _ _).mpr (by
    intro i
    apply LinearMap.ext
    intro z
    change (X i z.1,Y i 0) = (X i z.1,(0:V))
    rw [map_zero])⟩

def second : algebra X Y :=
  ⟨LinearMap.prodMap 0 1,(belongs _ _ _).mpr (by
    intro i
    apply LinearMap.ext
    intro z
    change (X i 0,Y i z.2) = ((0:V),Y i z.2)
    rw [map_zero])⟩

theorem first_sq : first X Y * first X Y = first X Y := Subtype.ext rfl
theorem second_sq : second X Y * second X Y = second X Y := Subtype.ext rfl

def exchange (a : (End k V)ˣ) : End k (V × V) :=
  (LinearMap.prodMap (↑a⁻¹ : End k V) (↑a : End k V)).comp
    (LinearEquiv.prodComm k V V).toLinearMap

theorem opposite (a : (End k V)ˣ) (x : V) : (↑a⁻¹ : End k V) (a.val x) = x := by
  rw [← End.mul_apply,Units.inv_mul,End.one_apply]

theorem forward (a : (End k V)ˣ) (x : V) : a.val ((↑a⁻¹ : End k V) x) = x := by
  rw [← End.mul_apply,Units.mul_inv,End.one_apply]

theorem involution (a : (End k V)ˣ) : exchange a * exchange a = 1 := by
  apply LinearMap.ext
  rintro ⟨x,y⟩
  exact Prod.ext (opposite a x) (forward a y)

variable {X Y} {a : (End k V)ˣ}

theorem exchange_mem (h : Intertwines X Y a) : exchange a ∈ algebra X Y := by
  rw [belongs]
  intro i
  apply LinearMap.ext
  rintro ⟨x,y⟩
  exact Prod.ext (congrArg (fun t : End k V => t y) (intertwine_inv h i).symm)
    (congrArg (fun t : End k V => t x) (h i).symm)

def swapper (h : Intertwines X Y a) : (algebra X Y)ˣ where
  val := ⟨exchange a,exchange_mem h⟩
  inv := ⟨exchange a,exchange_mem h⟩
  val_inv := Subtype.ext (involution a)
  inv_val := Subtype.ext (involution a)

theorem swapped (h : Intertwines X Y a) :
    second X Y * (swapper h).val = (swapper h).val * first X Y := by
  apply Subtype.ext
  apply LinearMap.ext
  rintro ⟨x,y⟩
  exact Prod.ext (map_zero (↑a⁻¹ : End k V)).symm rfl

end QIso.Congruence.Block
