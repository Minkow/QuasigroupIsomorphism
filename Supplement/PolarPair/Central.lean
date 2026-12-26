import Supplement.PolarPair.Extract
import Supplement.PolarPair.Split

/-!
# Recovering the long roots

When some vector is nonsingular the commutator formula supplies the
necessary scalar. When every vector is singular the residual space
vanishes. Two short roots expose the stored long root.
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
variable {n : ℕ} {C : Chart O n} {m : 4 ≤ n} {i j : Fin n}
namespace Packet
variable (B : Packet C m)

variable [Finite V] (l : ContainsLinear C H) (h : B.matrix ∈ H)
include l h

theorem gets_central (sub : H ≤ fullGroup O) : HasLong H O (E C (site m 3)) B.d := by
  have d := apart m (by decide : (3 : Fin 4) ≠ 2)
  by_cases b : FullDegree.Flat O
  · obtain ⟨x,y,a,r⟩ := B.flat b
    rcases B.branch with ⟨j,sz,u,v⟩|⟨_,_,k,_⟩
    · have neg := B.negative l h sub (low_away (m := m) 2 sz) 1
      have pos := B.positive l h sub (low_away (m := m) 3 sz) 1
      rw [one_smul] at neg pos
      have s := B.fst
      have t := B.snd
      rw [x,map_zero,zero_add,u,a] at s
      rw [y,map_zero,zero_add,v,r] at t
      obtain ⟨g,k,p⟩ := pos
      obtain ⟨f,_,w⟩ := B.seed.good.realize (singE C (site m 3))
      have z := w.slide.mul p.slide (singE C _) (O.B.zero_right _) (EE C _ _)
      rw [zero_add,O.B.zero_left,mul_zero,add_zero,add_zero] at z
      have e : B.r = f*g := LinearEquiv.ext (fun i => (t i).trans (z i).symm)
      have m : B.r ∈ H := (H.mul_mem_cancel_left (neg.mem s.short)).mp h
      rw [e] at m
      exact ⟨f,(H.mul_mem_cancel_right k).mp m,w⟩
    exact False.elim (k a)
  obtain ⟨a,r⟩ := FullDegree.coefficient B.seed.good b
  have t := l.positive d 1
  rw [one_smul] at t
  obtain ⟨g,mg,k⟩ := t
  obtain ⟨j,mj,p⟩ := B.positive l h sub d a
  refine ⟨⁅g,j⁆,?_,FullDegree.scalar_formula (singE C _) (by rw [EF,if_neg d])
    (by rw [O.B.scale,EE,mul_zero]) k.slide p.slide ?_ r⟩
  · rw [commutatorElement_def]
    exact H.mul_mem (H.mul_mem (H.mul_mem mg mj) (H.inv_mem mg)) (H.inv_mem mj)
  rw [O.B.scale,FE,if_pos rfl,mul_one]

theorem points (sub : H ≤ fullGroup O) :
    FullAt H O (E C (site m 0)) ∧ FullAt H O (F C (site m 0)) := by
  obtain ⟨f,u,v,s⟩ := l.send_E (site m 3) (site m 0)
  have t := (B.gets_central l h sub).conj u v
  rw [s] at t
  have p : FullAt H O (E C (site m 0)) :=
    ⟨nzE _ _,singE _ _,seed_all B.seed (singE _ _) (l.scale_E (by omega) _) t,B.grows l h sub⟩
  refine ⟨p,?_⟩
  have q := p.conj (H.inv_mem u) (sub (H.inv_mem u))
  rw [show f⁻¹ (E C (site m 0)) = E C (site m 3) by rw [←s]; exact f.symm_apply_apply _] at q
  have ne := apart m (by decide : (3 : Fin 4) ≠ 0)
  obtain ⟨g,k,u⟩ := to_other ne (B.positive l h sub ne) (B.negative l h sub ne)
  exact u ▸ q.conj k (sub k)

end Packet

end QIso.Supplement.PolarPair
