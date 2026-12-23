import Quasigroup.DistanceParts
import Quasigroup.DistanceIndicator

/-! Under the Chinese remainder projections the two restricted fibres combine injectively inside the original fibre. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Distance
open Finset
universe u v w i j t
variable {X : Type u} [AddCommGroup X] {R : Type v} [CommRing R]
  {a b m n p k : ℕ} {f g : X → R}
variable {I : Type i} {Y : Type w} [Fintype X] [Fintype I]
variable (h : m.Coprime n) (q : I → X → ZMod (m*n)) (x : X)

def restrict (q : I → X → ZMod k) (x : X) (c : ZMod k →+* ZMod m)
    (i : I) (v : part m X) := c (q i (x+v.val))

omit [Fintype X] [Fintype I] in
theorem restrict_degree {q : I → X → ZMod k} (v : ∀ i, Degree a (q i))
    (c : ZMod k →+* ZMod m) (i : I) : Degree a (restrict q x c i) :=
  ((v i).map c).affine (part m X).subtype x

def left : ZMod (m*n) →+* ZMod m :=
  (RingHom.fst _ _).comp (ZMod.chineseRemainder h).toRingHom

def right : ZMod (m*n) →+* ZMod n :=
  (RingHom.snd _ _).comp (ZMod.chineseRemainder h).toRingHom

theorem slice {q : I → X → ZMod k} {c : ZMod k →+* ZMod m}
    {v : part m X} (b : v ∈ fibre (restrict q x c) 0) (i : I) :
    c (q i (x+v.val)) = c (q i x) := by
  simpa [restrict] using (mem_fibre.mp b i)

theorem joint (v : ∀ i, Degree a (q i)) :
    (fibre (restrict q x (left h)) 0).card * (fibre (restrict q x (right h)) 0).card ≤
      (fibre q x).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (combine x) _ (combine_injective h x).injOn
  intro y e
  obtain ⟨b,c⟩ := mem_product.mp e
  apply mem_fibre.mpr
  intro i
  apply (ZMod.chineseRemainder h).injective
  apply Prod.ext
  · exact (((v i).map (left h)).avoid h (part_zero y.2) (x+y.1.val)).trans (slice x b i)
  change right h (q i (x+y.1.val+y.2.val)) = right h (q i x)
  rw [add_right_comm]
  exact (((v i).map (right h)).avoid h.symm (part_zero y.1) (x+y.2.val)).trans (slice x c i)

end QIso.Distance

