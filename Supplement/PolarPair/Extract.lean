import Supplement.PolarPair.Values
import Supplement.PolarPair.Probe

/-!
# Extracting all short roots and residual parameters

Use a second mixed shear at position one to read a nonzero
component. The root based at position zero sees neither of the
two distinguished positions move.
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
  {H : Subgroup (V ≃ₗ[K] V)}
open Trim
variable {n : ℕ} {C : Chart O n} {i j : Fin n}
variable {m : 4 ≤ n}

theorem low_ne {j : Fin n} {k : Fin 4} (a : k.val < 2) (h : 2 ≤ j.val) : site m k ≠ j :=
  fun e => a.not_ge (h.trans_eq (congrArg Fin.val e).symm)

namespace Packet
variable (B : Packet C m)

theorem fix_E0 : B.matrix (E C (site m 0)) = E C (site m 0) := B.fix_E (by decide)

variable (l : ContainsLinear C H) (h : B.matrix ∈ H) (sub : H ≤ fullGroup O)
include l h sub

theorem positive (ne : i ≠ j) : Roots H O (E C i) (E C j) := by
  obtain ⟨k,r,t⟩ := B.hit_F
  have s (a : Fin 4) (d : a.val < 2) : O.B (E C (site m a)) (B.matrix (F C k)) = 0 := by
    have e := B.iso.1 (E C (site m a)) (F C k)
    rwa [B.fix_E (by omega),EF,if_neg (low_ne d r)] at e
  have u := (l.positive (low_ne (m := m) (k := 0) (by decide) r)).conj h B.iso
  rw [B.fix_E0] at u
  apply all_E l _ (apart m (by decide : (0 : Fin 4) ≠ 1)) ne
  exact u.probe (l.mixed (apart m (by decide))) (singE _ _) ((singF _ _).image B.iso)
    (s 0 (by decide)) (by rw [EF,if_neg (apart m (by decide))]) (EE _ _ _)
    (O.B.flip_zero (s 1 (by decide))) t sub

theorem negative (ne : i ≠ j) : Roots H O (F C i) (F C j) := by
  obtain ⟨k,r,t⟩ := B.hit_E
  have s (a : Fin 4) (d : a.val < 2) : O.B (F C (site m a)) (B.matrix (E C k)) = 0 := by
    have e := B.iso.1 (F C (site m a)) (E C k)
    rwa [B.fix_F (by omega),FE,if_neg (low_ne d r)] at e
  have u := (l.mixed (low_ne (m := m) (k := 0) (by decide) r).symm).conj h B.iso
  rw [B.fix_F (by decide)] at u
  apply all_F l _ (apart m (by decide : (0 : Fin 4) ≠ 1)) ne
  exact u.probe (l.positive (apart m (by decide))) (singF _ _) ((singE _ _).image B.iso)
    (s 0 (by decide)) (by rw [FE,if_neg (apart m (by decide))]) (FF _ _ _)
    (O.B.flip_zero (s 1 (by decide))) t sub

theorem grows : ∀ w, O.B (E C (site m 0)) w = 0 → w ∈ growth H (singE C (site m 0)) := by
  let U := growth H (singE C (site m 0))
  have e (j : Fin n) : E C j ∈ U := by
    by_cases eq : site m 0 = j
    · subst j
      exact own _ _
    exact (B.positive l h sub eq).grows _ (EE _ _ _)
  have f (j : Fin n) (r : site m 0 ≠ j) : F C j ∈ U :=
    (l.positive r).grows _ (by rw [EF,if_neg r])
  apply perpendicular C (site m 0) e f
  have f₂ := f (site m 2) (apart m (by decide))
  have first : tail C (B.b 0) + B.u ∈ U := by
    have t := grow_move (e (site m 2)) h B.iso B.fix_E0
    rw [B.eval,B.right_E] at t
    exact read_extra B.fst f₂ (by rw [FE,if_pos rfl]; exact one_ne_zero) (e _) t
  have second : tail C (B.b 1) + B.v ∈ U := by
    have p := f (site m 3) (apart m (by decide))
    have t := grow_move p h B.iso B.fix_E0
    rw [B.eval,B.fst.stable f₂ first] at t
    exact read_extra B.snd (e _) (by rw [EF,if_pos rfl]; exact neg_ne_zero.mpr (eta_ne O)) p t
  have extra : B.u ∈ U ∧ B.v ∈ U := by
    rcases B.branch with ⟨j,r,a,b⟩|⟨a,b,_⟩
    · rw [a,b]
      exact ⟨f _ (low_away _ r),e _⟩
    rw [a,b]
    exact ⟨U.zero_mem,U.zero_mem⟩
  apply B.span
  intro i
  fin_cases i
  · exact (U.add_mem_iff_left extra.1).mp first
  exact (U.add_mem_iff_left extra.2).mp second

end Packet

end QIso.Supplement.PolarPair
