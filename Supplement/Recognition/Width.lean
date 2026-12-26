import Supplement.Recognition.Sections

/-!
# Sections through a nonperpendicular pair

On a normalized hyperbolic pair, the polar equation asks for a
fixed point of the shape involution. The quadratic marking, if
present, imposes the additional equation that the parameter vanish.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Polar Isometry
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]

def Admissible (O : Model K V) (a : K) := a = O.s.star a ∧ (O.marked = true → a = 0)
abbrev Parameters (O : Model K V) := {a : K // Admissible O a}
def width (O : Model K V) := Nat.card (Parameters O)

theorem zero_admissible (O : Model K V) : Admissible O 0 := ⟨(map_zero _).symm,fun _ => rfl⟩

theorem width_pos [Finite K] (O : Model K V) : 0 < width O := by
  letI : Nonempty (Parameters O) := ⟨⟨0,zero_admissible O⟩⟩
  exact Nat.card_pos

variable {O : Model K V} {X Y : PolarPoint O} {x y : V}

theorem admissible_iff (s : Singular O x) (t : Singular O y) (h : O.B y x = 1) (a : K) :
    Singular O (y+a•x) ↔ Admissible O a := by
  have b : O.B (y+a•x) (y+a•x) = a - O.s.star a := by
    rw [O.B.add_left,O.B.add,O.B.add,t.1,O.B.scale,O.B.scale,O.B.scale_left a x x,
      s.1,mul_zero,mul_zero,add_zero,O.swap y (a•x),O.B.scale,h,mul_one,zero_add,sub_eq_add_neg]
  have q (m : O.marked = true) : O.q (y+a•x) = a := by
    rw [(O.extra m).2.2,t.2,(s.scale _).2,O.B.scale,h,mul_one,zero_add,zero_add]
  rw [Singular,Admissible,b,sub_eq_zero]
  refine and_congr_right fun _ => ⟨fun k m => (q m).symm.trans k,fun k => ?_⟩
  cases m : O.marked with
  | true => exact (q m).trans (k m)
  | false => rw [(O.plain m).1]; rfl

theorem normalized (h : ¬ Orth X Y) :
    ∃ P : Pair O, P.u ∈ X.line ∧ P.v ∈ Y.line := by
  have n : O.B Y.vec X.vec ≠ 0 := fun k => h (Orth.flip k)
  let a := (O.B Y.vec X.vec)⁻¹
  have s := X.good.scale a
  have b : O.B Y.vec (a • X.vec) = 1 := by rw [O.B.scale]; exact inv_mul_cancel₀ n
  exact ⟨⟨_,_,s.1,Y.good.1,b,s.2,Y.good.2⟩,X.line.smul_mem a X.mem,Y.mem⟩

theorem pair_nz (P : Pair O) : P.u ≠ 0 ∧ P.v ≠ 0 :=
  ⟨fun e => one_ne_zero (P.vu.symm.trans (by rw [e]; simp)),
    fun e => one_ne_zero (P.vu.symm.trans (by rw [e]; simp))⟩

theorem width_count (h : ¬ Orth X Y) : Nat.card (SectionPts X Y) = width O := by
  obtain ⟨P,u,v⟩ := normalized h
  rw [section_card (pair_nz P).1 (pair_nz P).2 u v (nonorth_ne h)]
  exact Nat.card_congr (Equiv.subtypeEquivRight
    (admissible_iff (X.singular u) (Y.singular v) P.vu))

variable {L W : Type w} [Field L] [AddCommGroup W] [Module L W] {D : Model L W}
  [Finite K] [Finite V] [Finite L] [Finite W] (hi : 11 ≤ finrank K V) (hj : 11 ≤ finrank L W)
  {f : PolarPoint O ≃ PolarPoint D} (h : Collineation f)

include hi hj h

theorem Collineation.count (X Y : PolarPoint O) :
    Nat.card (SectionPts X Y) = Nat.card (SectionPts (f X) (f Y)) :=
  Nat.card_congr (f.subtypeEquiv fun Z =>
    and_congr (h.between hi hj X Y Z) (not_congr f.injective.eq_iff.symm))

theorem Collineation.field : Nat.card K = Nat.card L := by
  obtain ⟨X⟩ := has_points hi O
  obtain ⟨Y,n,k⟩ := adjacent hi X
  have e := h.count hi hj X Y
  rwa [orth_card n k,orth_card (f.injective.ne n) ((h X Y).mp k)] at e

theorem Collineation.width_eq : width O = width D := by
  obtain ⟨X⟩ := has_points hi O
  obtain ⟨Y,n⟩ := opposite X
  have e := h.count hi hj X Y
  rwa [width_count n,width_count (mt (h X Y).mpr n)] at e

end QIso.Supplement.Recognition
