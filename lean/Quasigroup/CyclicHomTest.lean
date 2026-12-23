import Quasigroup.CyclicSimpleDual
import Quasigroup.EliminationProbes

/-! An exact equivalence test for nontrivial irreducible modules. It needs one linear system on the actual generators, and no search for an invertible combination. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace QIso.CyclicScan
open Short
universe u v w
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
  {Y : Type w} [AddCommGroup Y] [DistribMulAction G Y]

open Module Elimination
variable (p : ℕ) [Fact p.Prime] [Module (ZMod p) X] [Module (ZMod p) Y]
  [FiniteDimensional (ZMod p) X] [FiniteDimensional (ZMod p) Y]
  (S : List G) (gen : Short.groupOf S = ⊤)

def solutions (X Y : Type*) [AddCommGroup X] [AddCommGroup Y]
    [Module (ZMod p) X] [Module (ZMod p) Y] [DistribMulAction G X] [DistribMulAction G Y]
    [FiniteDimensional (ZMod p) X] [FiniteDimensional (ZMod p) Y] :=
  probes S (finBasis (ZMod p) (X →ₗ[ZMod p] Y)).equivFun

def nonzero (X Y : Type*) [AddCommGroup X] [AddCommGroup Y]
    [Module (ZMod p) X] [Module (ZMod p) Y] [DistribMulAction G X] [DistribMulAction G Y]
    [FiniteDimensional (ZMod p) X] [FiniteDimensional (ZMod p) Y] :=
  (solutions p S X Y).any fun f => decide (f ≠ 0)

theorem count_solutions :
    (solutions p S X Y).length = finrank (ZMod p) X * finrank (ZMod p) Y := by
  rw [solutions,probe_count,finrank_linearMap]

include gen in
theorem detects : nonzero p S X Y = true ↔
    ∃ f : X →+ Y, f ≠ 0 ∧ ∀ (g : G) x, f (g • x) = g • f x := by
  let e := (finBasis (ZMod p) (X →ₗ[ZMod p] Y)).equivFun
  rw [nonzero,List.any_eq_true]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨f,m,n⟩
    exact ⟨f.toAddMonoidHom,fun eq => n (LinearMap.ext (fun x => DFunLike.congr_fun eq x)),
      (Elimination.complete S e gen f).mp (Submodule.subset_span m)⟩
  rintro ⟨f,n,c⟩
  by_contra! h
  have z : Submodule.span (ZMod p) {f | f ∈ solutions p S X Y} ≤ ⊥ :=
    Submodule.span_le.mpr (fun f a => (Submodule.mem_bot _).mpr (h f a))
  have t := (Submodule.mem_bot _).mp
    (z ((Elimination.complete S e gen (f.toZModLinearMap p)).mpr c))
  exact n (AddMonoidHom.ext (fun x => LinearMap.congr_fun t x))

include gen in
theorem equivalent [Nontrivial X] (a : Simple G X) (b : Simple G Y) :
    nonzero p S X Y = true ↔ ∃ e : X ≃+ Y, ∀ (g : G) x, e (g • x) = g • e x := by
  rw [detects p S gen]
  constructor
  · rintro ⟨f,n,h⟩
    exact ⟨AddEquiv.ofBijective f ⟨a.injective f h n,b.surjective f h n⟩,h⟩
  rintro ⟨e,h⟩
  refine ⟨e.toAddMonoidHom,?_,h⟩
  intro q
  obtain ⟨x,t⟩ := exists_ne (0:X)
  exact t (e.injective ((show e x = 0 from DFunLike.congr_fun q x).trans (map_zero e).symm))

end QIso.CyclicScan
