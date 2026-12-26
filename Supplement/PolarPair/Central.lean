import Supplement.PolarPair.Extract
import Supplement.PolarPair.Split

/-!
# Extracting the long root

After removing the positive short root, a single elementary matrix
commutes with every remaining component except the long root.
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
variable {n : ℕ} {C : Chart O n} {m : 8 ≤ n} {i j : Fin n}
namespace Packet
variable (B : Packet C m)

theorem commute_rest (r : site m 1 ≠ site m 4) :
    Commute (linear C (BlockTest.move K r 1)) (bundle B.a * B.neg) := by
  have iso := linear_iso C (by omega) (BlockTest.move K r 1)
  apply Commute.mul_right
  · apply Commute.list_prod_right
    intro a t
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp t
    exact (B.slides i).commutes iso (elementary_fixed_E r 1 (before m (by decide) i).symm)
      (tail_fixed C _ _)
  exact B.minus.commutes iso (elementary_fixed_F r 1 (apart m (by decide)))
    (elementary_fixed_F r 1 (apart m (by decide)))

theorem central_commutes : Commute (bundle B.a * B.neg) B.central := by
  have k : bundle B.a * B.neg ∈ fullGroup O :=
    inside O ((Recognition.Derived O).mul_mem (bundle_mem (fun i => (B.terms i).1)) B.neg_mem)
  apply B.long.slide.commutes k _ (map_zero _)
  change bundle B.a (B.neg (E C (site m 4))) = _
  rw [B.minus.slide.fixes (by rw [FE,if_neg (apart m (by decide))])
    (by rw [FE,if_neg (apart m (by decide))]),fixed_E B.slides]

variable (l : ContainsLinear C H) (h : B.matrix ∈ H)
include l h

theorem gets_central [Finite V] : HasLong H O (E C (site m 1)) B.d := by
  have r := apart m (by decide : (1 : Fin 8) ≠ 4)
  have t := B.positive l h (apart m (by decide : (4 : Fin 8) ≠ 5)) 1
  rw [one_smul] at t
  have w := H.mul_mem h (H.inv_mem (t.mem B.plus))
  rw [matrix,mul_inv_cancel_right,B.central_commutes.eq] at w
  have e := cut_right (l _) w (B.commute_rest r)
  exact extract_long B.long (singE C _) (singE C _) (EE _ _ _) B.seed.good
    (linear_iso C (by omega) _) (by rw [elementary_E,one_smul])
    (B.positive l h r.symm B.d) e

theorem points [Finite V] (sub : H ≤ fullGroup O) :
    FullAt H O (E C (site m 0)) ∧ FullAt H O (F C (site m 0)) := by
  have n : 5 ≤ n := by omega
  obtain ⟨f,u,v,s⟩ := l.send_E n (site m 1) (site m 0)
  have t := (B.gets_central l h).conj u v
  rw [s] at t
  have p : FullAt H O (E C (site m 0)) :=
    ⟨nzE _ _,singE _ _,seed_all B.seed (singE _ _) (l.scale_E n _) t,B.grows l h⟩
  refine ⟨p,?_⟩
  have q := p.conj (H.inv_mem u) (sub (H.inv_mem u))
  rw [show f⁻¹ (E C (site m 0)) = E C (site m 1) by rw [←s]; exact f.symm_apply_apply _] at q
  have ne := apart m (by decide : (1 : Fin 8) ≠ 0)
  obtain ⟨g,k,u⟩ := to_other ne (B.positive l h ne) (B.negative l h ne)
  exact u ▸ q.conj k (sub k)

end Packet

end QIso.Supplement.PolarPair
