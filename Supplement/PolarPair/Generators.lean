import Supplement.PolarPair.Propagate
import Supplement.PolarPair.Witness
import Quasigroup.WittRecover

/-!
# Two generators in high-dimensional polar groups

For a simple projectivization, the signed cycle and the single
combined element suffice. Only the rank bound and the axioms of
the form are used to construct them. The quotient argument uses
simplicity and a noncentral short root.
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
  {g h : V ≃ₗ[K] V} {H : Subgroup (V ≃ₗ[K] V)}


theorem pair [Finite K] [Finite V] [IsSimpleGroup (Projectivization (fullGroup O))]
    (hi : 35 < finrank K V) :
    ∃ a b : Projectivization (fullGroup O), Subgroup.closure {a,b} = ⊤ := by
  letI := Fintype.ofFinite K
  let n := Polar.depth K V
  let C := Polar.recover O
  have m : 16 ≤ n := by unfold n Polar.depth; omega
  have room : 5 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  obtain ⟨B⟩ := packet C hi m C.few
  obtain ⟨u,gen⟩ := IsCyclic.exists_monoid_generator (α := Kˣ)
  obtain ⟨A,f,w⟩ := LinearPair.lift room K (finRotate n)
  apply B.criterion (linear_mem C (by change 4 < n; omega) A) (B.second_mem room u)
  intro H h y
  obtain ⟨d,x⟩ := B.separate w u y
  have l := B.recover_linear w u gen h d x
  exact ⟨l,(H.mul_mem_cancel_left (l (BlockTest.move K (first_edge m) 1))).mp x⟩

end QIso.Supplement.PolarPair
