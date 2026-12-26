import Supplement.PolarPair.Values

/-!
# Extracting all short-root groups on distinct coordinate axes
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
  {g : V ≃ₗ[K] V} {H : Subgroup (V ≃ₗ[K] V)}
open Trim
variable {n : ℕ} {C : Chart O n} {m : 5 ≤ n} {i j : Fin n}
namespace Packet
variable (B : Packet C m)

theorem fix_E0 : B.matrix (E C (site m 0)) = E C (site m 0) :=
  B.fix_E (apart m (by decide)) (apart m (by decide))

theorem fix_F0 : B.matrix (F C (site m 0)) = F C (site m 0) :=
  B.fix_F (apart m (by decide)) (apart m (by decide))

variable (l : ContainsLinear C H) (h : B.matrix ∈ H)
include l h

theorem positive (ne : i ≠ j) : Roots H O (E C i) (E C j) := by
  have t := l.positive (apart m (by decide : (0 : Fin 5) ≠ 3))
  have u := t.conj h B.iso
  rw [B.hit_F,B.fix_E0] at u
  apply all_E l (by omega) _ (apart m (by decide : (0 : Fin 5) ≠ 4)) ne
  exact u.remove t (neg_ne_zero.mpr one_ne_zero) (singE C _) (singF C _)
    (by rw [EF,if_neg (apart m (by decide))]) (EE _ _ _)
    (by rw [FE,if_neg (apart m (by decide))])

theorem negative (ne : i ≠ j) : Roots H O (F C i) (F C j) := by
  have t := l.mixed (apart m (by decide : (3 : Fin 5) ≠ 0))
  have u := t.conj h B.iso
  rw [B.hit_E,B.fix_F0] at u
  apply all_F l (by omega) _ (apart m (by decide : (0 : Fin 5) ≠ 2)) ne
  exact u.remove t ((map_ne_zero O.s.σ).mpr (eta_ne O)) (singF C _) (singE C _)
    (by rw [FE,if_neg (apart m (by decide))]) (FF _ _ _)
    (by rw [EF,if_neg (apart m (by decide))])

theorem grows : ∀ w, O.B (E C (site m 0)) w = 0 → w ∈ growth H (singE C (site m 0)) := by
  let U := growth H (singE C (site m 0))
  have e (j : Fin n) : E C j ∈ U := by
    by_cases eq : site m 0 = j
    · subst j
      exact own _ _
    exact (B.positive l h eq).grows _ (EE _ _ _)
  have f (j : Fin n) (r : site m 0 ≠ j) : F C j ∈ U :=
    (l.positive r).grows _ (by rw [EF,if_neg r])
  apply perpendicular C (site m 0) e f
  have f₂ := f (site m 2) (apart m (by decide))
  have f₃ := f (site m 3) (apart m (by decide))
  have p := e (site m 4)
  have first : tail C (B.b 0) ∈ U := by
    have t := grow_move (e (site m 2)) h B.iso B.fix_E0
    rw [B.eval,B.right_E] at t
    apply read_extra B.fst f₂ _ ((B.minus.slide.stable f₂ f₃ _).mpr (e _)) t
    have k : B.neg (F C (site m 2)) = F C (site m 2) :=
      B.minus.slide.fixes (FF _ _ _) (FF _ _ _)
    have a := (inside O B.neg_mem).1 (F C (site m 2)) (E C (site m 2))
    rw [k,FE,if_pos rfl] at a
    exact a.trans_ne one_ne_zero
  have second : tail C (B.b 1) ∈ U := by
    have t := grow_move (f (site m 4) (apart m (by decide))) h B.iso B.fix_E0
    rw [B.eval,B.fst.stable f₂ first,B.minus.slide.stable f₂ f₃] at t
    have q := (B.plus.slide.stable p (e (site m 3)) _).mpr (f (site m 4) (apart m (by decide)))
    have j := (B.long.slide.stable p U.zero_mem _).mpr q
    apply read_extra B.snd p _ j t
    have k : B.central (B.pos (E C (site m 4))) = E C (site m 4) := by
      rw [B.plus.slide.fixes (EE _ _ _) (EE _ _ _),B.long,EE,mul_zero,zero_smul,add_zero]
    have a := (inside O B.central_mem).1 (B.pos (E C (site m 4))) (B.pos (F C (site m 4)))
    rw [k,(inside O B.pos_mem).1,EF,if_pos rfl] at a
    exact a.trans_ne (neg_ne_zero.mpr (eta_ne O))
  apply B.span
  intro i
  fin_cases i
  · exact first
  exact second

end Packet
end QIso.Supplement.PolarPair
