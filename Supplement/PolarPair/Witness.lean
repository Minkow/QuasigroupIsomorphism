import Supplement.PolarPair.Central
import Supplement.PolarPair.Simple

/-!
# A noncentral short root and the two-point criterion

The opposite shear witnesses noncentrality before we take the quotient.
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


theorem criterion [Finite V] [IsSimpleGroup (Projectivization (fullGroup O))]
    {a b : V ≃ₗ[K] V}
    (u : a ∈ Recognition.Derived O) (v : b ∈ Recognition.Derived O)
    (p : ∀ H : Subgroup (V ≃ₗ[K] V), a ∈ H → b ∈ H →
      ContainsLinear C H ∧ B.matrix ∈ H) :
    ∃ r s : Projectivization (fullGroup O), Subgroup.closure {r,s} = ⊤ := by
  have k : 4 < n := by omega
  have ij := apart m (by decide : (0 : Fin 16) ≠ 1)
  let r : Recognition.Derived O := ⟨_,linear_mem C k (BlockTest.move K ij 1)⟩
  let s : Recognition.Derived O := ⟨_,linear_mem C k (BlockTest.move K ij.symm 1)⟩
  have nz : r ∉ center (Recognition.Derived O) := by
    intro t
    apply BlockTest.opposite (K := K) ij
    have inj : Function.Injective (linear C) :=
      (Trim.faithful C).comp (Hyperbolic.levi_injective O.s)
    apply inj
    rw [map_mul,map_mul]
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp t s).symm
  have e := elementary_step C ij (1 : K)
  rw [one_smul] at e
  have f : O.B (F C (site m 2)) (E C (site m 2)) ≠ 0 := by simp [FE]
  refine by_points u v f ?_ r nz e (nzF _ _) (singF _ _) (singE _ _) ?_
  · intro H sub l w
    obtain ⟨t,c⟩ := p H l w
    exact (B.points t c (sub.trans (inside O))).symm
  rw [FE,if_neg ij.symm]

end Packet

end QIso.Supplement.PolarPair
