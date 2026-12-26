import Supplement.PolarPair.Extract
import Supplement.PolarPair.Split

/-!
# Recovering the long roots

When some vector is nonsingular the commutator formula supplies the
necessary scalar. When every vector is singular the residual space
vanishes, so the two known short roots expose the stored long root.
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

variable (l : ContainsLinear C H) (h : B.matrix ∈ H)
include l h

theorem gets_central : HasLong H O (E C (site m 4)) B.d := by
  have d := apart m (by decide : (4 : Fin 5) ≠ 3)
  by_cases b : FullDegree.Flat O
  · have q := B.positive l h d 1
    have r := B.negative l h (apart m (by decide : (2 : Fin 5) ≠ 3)) 1
    rw [one_smul] at q r
    obtain ⟨u,v⟩ := B.trivial_tail b
    have s := h
    rw [matrix,u,v,one_mul,one_mul] at s
    have k := (H.mul_mem_cancel_left (r.mem B.minus)).mp s
    exact ⟨_,(H.mul_mem_cancel_right (q.mem B.plus)).mp k,B.long⟩
  obtain ⟨a,r⟩ := FullDegree.coefficient B.seed.good b
  have t := l.positive d 1
  rw [one_smul] at t
  obtain ⟨g,mg,k⟩ := t
  obtain ⟨j,mj,p⟩ := B.positive l h d a
  refine ⟨⁅g,j⁆,?_,FullDegree.scalar_formula (singE C _) (by rw [EF,if_neg d])
    (by rw [O.B.scale,EE,mul_zero]) k.slide p.slide ?_ r⟩
  · rw [commutatorElement_def]
    exact H.mul_mem (H.mul_mem (H.mul_mem mg mj) (H.inv_mem mg)) (H.inv_mem mj)
  rw [O.B.scale,FE,if_pos rfl,mul_one]

theorem points (sub : H ≤ fullGroup O) :
    FullAt H O (E C (site m 0)) ∧ FullAt H O (F C (site m 0)) := by
  have n : 5 ≤ n := by omega
  obtain ⟨f,u,v,s⟩ := l.send_E n (site m 4) (site m 0)
  have t := (B.gets_central l h).conj u v
  rw [s] at t
  have p : FullAt H O (E C (site m 0)) :=
    ⟨nzE _ _,singE _ _,seed_all B.seed (singE _ _) (l.scale_E n _) t,B.grows l h⟩
  refine ⟨p,?_⟩
  have q := p.conj (H.inv_mem u) (sub (H.inv_mem u))
  rw [show f⁻¹ (E C (site m 0)) = E C (site m 4) by rw [←s]; exact f.symm_apply_apply _] at q
  have ne := apart m (by decide : (4 : Fin 5) ≠ 0)
  obtain ⟨g,k,u⟩ := to_other ne (B.positive l h ne) (B.negative l h ne)
  exact u ▸ q.conj k (sub k)

end Packet

end QIso.Supplement.PolarPair
