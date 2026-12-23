import Quasigroup.PrimitiveLinear
import Quasigroup.PrimeCutsGap
import Quasigroup.CliffordPlain
import Quasigroup.FinestAction

/-! Express an elementary abelian action as a prime-field module. The original group of automorphisms acts faithfully on this same vector space. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Factors.PrimeBridge
open Subgroup Tensor Tensor.Problem NaturalAction CyclicScan Gluing Clifford Moving
universe u v w
variable {E : Type u} [CommGroup E] [Finite E] {H : Subgroup (MulAut E)}
    {p : ℕ} [Fact p.Prime]
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 650000

omit [Finite E] [Fact p.Prime] in
theorem killed (e : Elementary E p) (x : Additive E) : p • x = 0 := by
  change Additive.ofMul (x.toMul ^ p) = Additive.ofMul 1
  rw [e.exponent]

def fieldSpace (e : Elementary E p) : Module (ZMod p) (Additive E) :=
  AddCommGroup.zmodModule (killed e)

def rep (H : Subgroup (MulAut E)) : DistribMulAction H (Additive E) where
  smul g x := Additive.ofMul (g.val x.toMul)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero g := congrArg Additive.ofMul (map_one g.val)
  smul_add g x y := congrArg Additive.ofMul (map_mul g.val x.toMul y.toMul)

attribute [local instance] rep

omit [Finite E] in
theorem injective (H : Subgroup (MulAut E)) :
    Function.Injective (SmallSlot.action H (Additive E)) := by
  intro g h e
  apply Subtype.ext
  exact MulEquiv.ext fun x => congrArg Additive.toMul (DFunLike.congr_fun e (Additive.ofMul x))

variable [Module (ZMod p) (Additive E)]

omit [Finite E] in
theorem irreducible (irr : Factors.Irreducible H) :
    ¬ Reducible (⊤ : Subgroup H) p (Additive E) := by
  rintro ⟨U,f,l,h⟩
  let K : Subgroup E := {
    carrier := {x | Additive.ofMul x ∈ U}
    one_mem' := U.zero_mem
    mul_mem' := fun a b => U.add_mem a b
    inv_mem' := fun a => U.neg_mem a }
  have s : Stable H K := fun g x hx => f ⟨g,mem_top _⟩ (Additive.ofMul x) hx
  rcases irr K s with u|u
  · apply l
    refine bot_unique fun x hx => ?_
    have a : x.toMul ∈ K := hx
    change x.toMul = (1 : E)
    exact Subgroup.mem_bot.mp (u ▸ a : x.toMul ∈ (⊥ : Subgroup E))
  · apply h
    apply top_unique
    intro x _
    exact (show x.toMul ∈ K from u.symm ▸ mem_top _)

end QIso.Factors.PrimeBridge

