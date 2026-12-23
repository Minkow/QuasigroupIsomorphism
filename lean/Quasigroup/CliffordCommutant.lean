import Quasigroup.CliffordOperators

/-! Intrinsic recovery of the constituent field from the additive centralizer. There is no field-splitting or primitivity assumption on the restricted module in this conclusion. -/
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

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 680000

def multiply (a : K) : E.U →+ E.U :=
  AddMonoidHom.mk' (fun x => a • x) (fun x y => smul_add a x y)

theorem scalar (s : E.Over K) (a : K) : E.endo (E.multiply a) :=
  fun g x => (s g a x).symm

variable [N.Normal] (i : Q.Irreducible) (a : Primitive Q)
  {E} {F H : E.U →+ E.U} (s : E.Over K)
  (lin : E.endo F) (lin' : E.endo H)

include i a lin lin' in
theorem unique (w : E.RankOne K) {x : E.U} (nz : x ≠ 0) (same : F x = H x) :
    F = H := by
  have n : E.copy x ≠ 0 := fun t => nz (E.copy.injective (t.trans (map_zero _).symm))
  apply AddMonoidHom.ext
  intro y
  obtain ⟨r,u⟩ := (isSimpleModule_iff_toSpanSingleton_surjective.mp
    (E.simple i a w)).2 (E.copy x) n (E.copy y)
  apply E.copy.injective
  change r • E.copy x = E.copy y at u
  rw [←eval,←eval,u.symm,intertwine lin r,intertwine lin' r,eval,eval,same]

include i a lin s in
theorem endomorphisms (w : E.RankOne K) : ∃! t : K, F = E.multiply t := by
  obtain ⟨z,f,n,u,t⟩ := w
  obtain ⟨y,e⟩ := u 1
  have b : F z = f (F y) • z := by
    simpa only [one_mul,e,one_smul] using commute lin (t 1) y
  have c : F = E.multiply (f (F y)) :=
    unique i a lin (E.scalar s _) ⟨z,f,n,u,t⟩ n b
  refine ⟨_,c,?_⟩
  intro d m
  exact smul_left_injective K n (DFunLike.congr_fun (m.symm.trans c) z)

end Embedded

theorem Realization.endomorphisms (T : Realization N) [N.Normal]
    (i : Q.Irreducible) (a : Primitive Q) (big : 9 ≤ T.rank)
    (F : T.E.U →+ T.E.U) (u : T.E.endo F) : ∃! c : T.K, F = T.E.multiply c :=
  Embedded.endomorphisms i a T.overK u (T.rank_one big)

end QIso.Clifford

