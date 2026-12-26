import Supplement.Recognition.Cliques
import Supplement.RowIdentification

/-!
# Reading the classical family from singular point geometry

The section size away from perpendicular pairs distinguishes the
alternating, unitary and marked cases. In even dimension the sign is
read from the existence of a half-dimensional totally singular space.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Polar Isometry
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
open Sesqui

def family (O : Model K V) : Family :=
  if width O = 1 then
    if Even (finrank K V) then
      if Half O then .plus else .minus
    else .oddOrthogonal
  else if width O = Nat.card K then .symplectic else .unitary

variable {O : Model K V}

theorem marked_width (m : O.marked = true) : width O = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  exact ⟨⟨fun x y => Subtype.ext ((x.property.2 m).trans (y.property.2 m).symm)⟩,
    ⟨⟨0,zero_admissible O⟩⟩⟩

theorem marked_half (m : O.marked = true) : Half O ↔ Split K O.q := by
  refine ⟨?_,?_⟩
  · rintro ⟨U,h,t⟩
    exact ⟨U,t,h.2⟩
  rintro ⟨U,t,h⟩
  refine ⟨U,⟨fun x a y b => ?_,h⟩,t⟩
  have k := (O.extra m).2.2 x y
  rw [h _ (U.add_mem a b),h _ a,h _ b,zero_add,zero_add] at k
  exact k.symm

theorem alternating_width [Nontrivial V] (u : O.marked = false) (a : O.B.Alternating) :
    width O = Nat.card K := by
  apply Nat.card_congr
  apply Equiv.subtypeUnivEquiv
  intro c
  refine ⟨?_,fun t => by rw [u] at t; contradiction⟩
  obtain ⟨x,y,e⟩ := Symmetry.every O.B c
  have b := O.B.skew a x y
  rw [O.swap x y,e,neg_inj] at b
  exact b.symm

theorem unitary_width [Finite K] (m : O.marked = false)
    (n : ∃ c, O.B.σ c ≠ c) (h : O.B.ε = 1) :
    width O ≠ 1 ∧ width O ≠ Nat.card K := by
  rw [O.sign,neg_eq_iff_eq_neg] at h
  rw [O.twist] at n
  obtain ⟨c,k⟩ := n
  have star (a : K) : O.s.star a = -O.s.σ a := by
    change O.s.η * O.s.σ a = _
    rw [h,neg_one_mul]
  have e : Admissible O (c - O.s.σ c) := by
    refine ⟨?_,fun t => by rw [m] at t; contradiction⟩
    rw [star,map_sub,O.s.invol,neg_sub]
  constructor
  · intro t
    have l := (Nat.card_eq_one_iff_unique.mp t).1
    exact k ((sub_eq_zero.mp (congrArg (fun a : Parameters O => a.val)
      (@Subsingleton.elim _ l ⟨_,e⟩ ⟨_,zero_admissible O⟩))).symm)
  intro t
  obtain ⟨l⟩ := Finite.card_eq.mp (show Nat.card (Parameters O) = Nat.card K from t)
  have all (a : K) : Admissible O a := by
    have j : Function.Injective (fun x : K => (l.symm x).val) :=
      Subtype.val_injective.comp l.symm.injective
    obtain ⟨v,q⟩ := Finite.surjective_of_injective j a
    exact q ▸ (l.symm v).property
  have one := (all 1).1
  rw [star,map_one] at one
  have r := (all c).1
  rw [star,←neg_one_mul,←one,one_mul] at r
  exact k r.symm

theorem Collineation.family_eq {L W : Type w} [Field L] [AddCommGroup W] [Module L W]
    {D : Model L W} [Finite K] [Finite V] [Finite L] [Finite W]
    (hi : 11 ≤ finrank K V) (hj : 11 ≤ finrank L W)
    {f : PolarPoint O ≃ PolarPoint D} (h : Collineation f) : family O = family D := by
  have k : Half O ↔ Half D := ⟨h.half hi hj,h.symm.half hj hi⟩
  unfold family
  simp only [h.dim hi hj,h.width_eq hi hj,k,h.field hi hj]

end QIso.Supplement.Recognition
