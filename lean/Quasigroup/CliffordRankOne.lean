import Quasigroup.CliffordRealization
import Quasigroup.CliffordCommonVector

/-! One rank-one direction with all coefficients proves simplicity over the prime field, even in a reducible ambient restriction. The elements witnessing it need act as prescribed only on this copy. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Clifford
open Submodule Module
universe u v w t
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V]
  {R : Type w} [Ring R] [Module R V]

open Tensor Tensor.Problem Tensor.Problem.NaturalAction CyclicScan Subgroup
  Cut Moving
variable {p : ℕ} [Fact p.Prime] {Q : Problem.{u,v,w} p}
  {m l c d : ℕ}

variable {N : Subgroup Q.Marginal}

namespace Embedded
variable (E : Embedded N) {K : Type v} [Field K] [Module K E.U]
open Polar.Symmetry
local notation "Alg" => algebra Q.Marginal.subtype N

def inside := invariant Q.Marginal.subtype N E.inc.range E.stable

theorem inside_ne : E.inside ≠ ⊥ := by
  intro h
  apply E.nonzero
  apply bot_unique
  intro x m
  have e : x ∈ E.inside := m
  rwa [h,Submodule.mem_bot] at e

def operator (f : E.U → E.U) := ∃ r : Alg, ∀ x, r • E.inc x = E.inc (f x)

theorem displacement {u : E.U → E.U} (e : ∃ g, ∀ x, E.act g x = u x) :
    E.operator (fun x => u x - x) := by
  obtain ⟨g,h⟩ := e
  refine ⟨coefficient Q.Marginal.subtype N g - 1,fun x => ?_⟩
  rw [sub_smul,one_smul,map_sub,←h,E.eqn]
  rfl

theorem product {u v : E.U → E.U} (a : E.operator u) (b : E.operator v) :
    E.operator (fun x => u (v x)) := by
  obtain ⟨r,a⟩ := a
  obtain ⟨s,b⟩ := b
  exact ⟨r*s,fun x => by rw [mul_smul,b,a]⟩

def RankOne (K : Type v) [Field K] [Module K E.U] :=
  ∃ (u : E.U) (f : E.U → K), u ≠ 0 ∧ Function.Surjective f ∧
    ∀ c : K, E.operator (fun x => (c * f x) • u)

variable [N.Normal] (i : Q.Irreducible) (a : Primitive Q)

include i a in
theorem simple (w : E.RankOne K) : IsSimpleModule (algebra Q.Marginal.subtype N) E.inside := by
  haveI : Nontrivial Q.X := E.inj.nontrivial
  let M := motion Q.Marginal.subtype N
  have h : M.Irreducible := marginal_irr i
  haveI := M.semisimple h
  obtain ⟨u,f,nz,s,t⟩ := w
  have z : E.inc u ≠ 0 := fun r => nz (E.inj (r.trans (map_zero _).symm))
  refine simple_of_common E.inside E.inside_ne _ z ?_
  intro S l ne
  obtain ⟨r,b⟩ := t 1
  obtain ⟨x,q⟩ := s 1
  have hit : r • E.inc x ≠ 0 := by simpa only [b,q,one_mul,one_smul] using z
  obtain ⟨y,v,ny⟩ := M.detects_operator h (marginal_prim a) S ne hit
  obtain ⟨y,rfl⟩ := (show y ∈ E.inc.range from l v)
  have p : f y ≠ 0 := by
    intro e
    apply ny
    simp only [b,e,mul_zero,zero_smul,map_zero]
  obtain ⟨r',b'⟩ := t (f y)⁻¹
  have j := S.smul_mem r' v
  simpa only [b',inv_mul_cancel₀ p,one_smul] using j

end Embedded

end QIso.Clifford

