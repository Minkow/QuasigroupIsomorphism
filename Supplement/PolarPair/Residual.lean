import Supplement.PolarPair.Span

/-!
# Producing translations with a residual parameter

A vector in the remainder need not be singular. Add a vector of an
unused hyperbolic plane to make it singular, then remove the two
auxiliary coordinates by short roots. The central coefficient is free.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarPair
open Module Submodule Subgroup Recognition Isometry
open Polar hiding step
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z w : V} {t d : K}
  {g h : V ≃ₗ[K] V} {H : Subgroup (V ≃ₗ[K] V)}
open Trim Hyperbolic
variable {n : ℕ} (C : Chart O n) {i j : Fin n}

theorem residual_slide [Finite V] [Finite K] (hi : 35 < finrank K V) (ij : i ≠ j)
    (w : C.W) : HasSlide (Recognition.Derived O) O (E C i) (tail C w) := by
  let v := tail C w + F C j
  have vj : O.B v (E C j) = 1 := by
    unfold v
    rw [O.B.add_left,O.B.flip_zero (E_tail C j w),FE,if_pos rfl,zero_add]
  obtain ⟨c,_,b,q⟩ := O.adjust (singE C j).1 (singE C j).2 vj
  have vz : Singular O (v+c • E C j) := ⟨b,q⟩
  have e : O.B (E C i) (v+c • E C j) = 0 := by
    unfold v
    rw [O.B.add,O.B.add,E_tail,EF,if_neg ij,O.B.scale,EE,mul_zero,zero_add,zero_add]
  have u := short_derived hi (singE C i) vz e
  have t : O.B (E C i) (-c • E C j) = 0 := by rw [O.B.scale,EE,mul_zero]
  have r := short_derived hi (singE C i) ((singE C j).scale (-c)) t
  have k := u.slide.add r.slide (singE C i) e t
  rw [neg_smul,add_assoc,add_neg_cancel,add_zero] at k
  have y : O.B (E C i) (- (1:K) • F C j) = 0 := by rw [O.B.scale,EF,if_neg ij,mul_zero]
  have z := short_derived hi (singE C i) ((singF C j).scale (-1)) y
  have d : O.B (E C i) v = 0 := by unfold v; rw [O.B.add,E_tail,EF,if_neg ij,zero_add]
  have p := k.add z.slide (singE C i) d y
  unfold v at p
  rwa [neg_one_smul,add_assoc,add_neg_cancel,add_zero] at p

theorem choose_slides [Finite V] [Finite K] (hi : 35 < finrank K V)
    (size : 5 ≤ n) (s : Fin 4 → Fin n) (w : Fin 4 → C.W) :
    ∃ (a : Fin 4 → V ≃ₗ[K] V) (d : Fin 4 → K), ∀ i,
      a i ∈ Recognition.Derived O ∧ Slide O (E C (s i)) (tail C (w i)) (d i) (a i) := by
  have t (i : Fin 4) : HasSlide (Recognition.Derived O) O (E C (s i)) (tail C (w i)) := by
    obtain ⟨j,m,_⟩ := Coefficient.pick4 (by rwa [Fintype.card_fin] : 5 ≤ Fintype.card (Fin n))
      (s i) (s i) (s i) (s i)
    exact residual_slide C hi m.symm _
  unfold HasSlide at t
  choose a m d h using t
  exact ⟨a,d,fun i => ⟨m i,h i⟩⟩

end QIso.Supplement.PolarPair
