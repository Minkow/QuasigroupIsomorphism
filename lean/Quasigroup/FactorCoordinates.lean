import Quasigroup.ReflexiveSlot

/-! The usual coordinates, with action through projection to one
specific special linear factor, satisfy the slot test. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.BlockTest.Factors
open Matrix Standard Gluing Gluing.Patch Tensor
attribute [local instance] naturalAction contra Tensor.diagonal
universe i u v w t d r
variable {p : ℕ} [Fact p.Prime] (F : Factors.{i,u,v} p)

abbrev Space (j : F.I) := F.N j → F.K j

def coordinate (j : F.I) : DistribMulAction F.group (F.Space j) :=
  DistribMulAction.compHom _ (Pi.evalMonoidHom F.factor j)

attribute [local instance] coordinate

omit [Fact p.Prime] in
theorem standard_slot (j : F.I) : F.Slot (F.Space j) := by
  intro k
  by_cases e : j = k
  · subst k
    have eq : DistribMulAction.compHom (F.Space j) (F.inject j) =
        naturalAction (F.K j) (F.N j) := by
      apply DistribMulAction.ext
      funext g v
      change ((Pi.mulSingle j g : F.group) j) • v = g • v
      rw [Pi.mulSingle_eq_same]
    rw [eq]
    exact .inr (.inl ⟨⟨.refl _,fun _ _ => rfl⟩⟩)
  left
  intro g v
  change ((Pi.mulSingle k g : F.group) j) • v = v
  rw [Pi.mulSingle_eq_of_ne e,one_smul]

theorem standard_dual (j : F.I) : F.Slot (Covector p (F.Space j)) :=
  (F.standard_slot j).dual

variable {F} {J : Type r} [Finite J]
    {A : J → Type w} [∀ j, AddCommGroup (A j)] [∀ j, Module (ZMod p) (A j)]
    [∀ j, Finite (A j)] [∀ j, DistribMulAction F.group (A j)]
    {B : J → Type t} [∀ j, AddCommGroup (B j)] [∀ j, Module (ZMod p) (B j)]
    [∀ j, Finite (B j)] [∀ j, DistribMulAction F.group (B j)]

theorem tensor_sum (h : ∀ j, F.Slot (A j)) (k : ∀ j, F.Slot (B j)) :
    AllSections p F.group (∀ j, A j ⊗[ZMod p] B j) := by
  intro M _ _ _ _ R
  exact AllSections.family (p := p) (A := fun j => A j ⊗[ZMod p] B j)
    (fun j => (h j).tensor (k j)) R

end QIso.BlockTest.Factors
