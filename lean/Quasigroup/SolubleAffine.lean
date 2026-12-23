import Quasigroup.MixedFlags

/-! A soluble linear image by itself needs no matrix oracle. The
trivial matrix component supplies a flag with prime-order factors. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Mixed
open Short Schreier Glue Gluing Tensor Soluble.Linear
universe u v w r t
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    {C : Type w} [Group C] {D : Type r} [Group D]
    [DistribMulAction C M] [DistribMulAction D M]
    {p a b N : ℕ}

variable [Finite G] [DistribMulAction G M] [Finite M]

omit [Finite G] [Finite M] in
theorem fixed_bot (g : (⊥ : Subgroup G)) (v : M) : g • v = v := by
  change g.val • v = v
  rw [Subgroup.mem_bot.mp g.property,one_smul]

def no_left (G : Type u) [Group G] (M : Type v) [AddCommGroup M] [DistribMulAction G M] :
    Maps G (⊥ : Subgroup G) G M :=
  ⟨1,MonoidHom.id G,fun _ _ => (one_smul (⊥ : Subgroup G) _).symm⟩

def affine [pr : Fact p.Prime] (k : ∀ x : M, p • x = 0) (cy : Powers (additiveRep G M) N)
    (sol : IsSolvable (Image G M)) {member : G → List G → Bool}
    (ok : ∀ g L, member g L = true ↔ g ∈ groupOf L) : Gluing.Calls.Solver G M := by
  letI modp : Module (ZMod p) M := AddCommGroup.zmodModule k
  letI dimp : FiniteDimensional (ZMod p) M := Module.Finite.of_finite
  have a : Actions (⊥ : Subgroup G) G M p N := by
    refine ⟨?_,k,cy⟩
    intro c d x
    rw [fixed_bot,fixed_bot]
  letI := imageAct G M
  letI : Finite (Image G M) := Finite.of_surjective _ (additiveRep G M).rangeRestrict_surjective
  exact solver a.image (@trivialMatrix M _ ↥(⊥ : Subgroup G) _ _ fixed_bot p pr modp dimp) (no_left G M).image ok

end QIso.Mixed
