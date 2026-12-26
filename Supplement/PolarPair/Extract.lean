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
variable {n : ℕ} {C : Chart O n} {m : 16 ≤ n} {i j : Fin n}
namespace Packet
variable (B : Packet C m)

theorem fix_E2 : B.matrix (E C (site m 2)) = E C (site m 2) :=
  B.fix_E (apart m (by decide)) (apart m (by decide))

theorem fix_F2 : B.matrix (F C (site m 2)) = F C (site m 2) :=
  B.fix_F (apart m (by decide)) (apart m (by decide)) (before m (by decide))

variable (l : ContainsLinear C H) (h : B.matrix ∈ H)
include l h

theorem positive (ne : i ≠ j) : Roots H O (E C i) (E C j) := by
  have t := l.positive (apart m (by decide : (2 : Fin 16) ≠ 9))
  have u := t.conj h B.iso
  rw [B.hit_F,B.fix_E2] at u
  apply all_E l (by omega) _ (apart m (by decide : (2 : Fin 16) ≠ 8)) ne
  exact u.remove t (neg_ne_zero.mpr one_ne_zero) (singE C _) (singF C _)
    (by rw [EF,if_neg (apart m (by decide))]) (EE _ _ _)
    (by rw [FE,if_neg (apart m (by decide))])

theorem negative (ne : i ≠ j) : Roots H O (F C i) (F C j) := by
  have t := l.mixed (apart m (by decide : (4 : Fin 16) ≠ 2))
  have u := t.conj h B.iso
  rw [B.hit_E,B.fix_F2] at u
  apply all_F l (by omega) _ (apart m (by decide : (2 : Fin 16) ≠ 5)) ne
  exact u.remove_one t (singF C _) (singE C _)
    (by rw [FE,if_neg (apart m (by decide))]) (FF _ _ _)
    (by rw [EF,if_neg (apart m (by decide))])

theorem grows : ∀ w, O.B (E C (site m 2)) w = 0 → w ∈ growth H (singE C (site m 2)) := by
  let U := growth H (singE C (site m 2))
  have e (j : Fin n) : E C j ∈ U := by
    by_cases eq : site m 2 = j
    · subst j
      exact own _ _
    exact (B.positive l h eq).grows _ (EE _ _ _)
  have f (j : Fin n) (r : site m 2 ≠ j) : F C j ∈ U :=
    (l.positive r).grows _ (by rw [EF,if_neg r])
  apply perpendicular C (site m 2) e f
  apply B.span
  intro i
  have k := f (last m i) (before m (by decide) i).symm
  have q := grow_move k h B.iso B.fix_E2
  rw [B.mixed_action] at q
  exact read_extra B.slides (last_inj m) e i k q

end Packet

end QIso.Supplement.PolarPair
