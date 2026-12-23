import Quasigroup.JointMarginal

/-! A single sift table for the joint image inside the direct
product of its marginal groups. Testing independence requires only the
entries of the generator list of the first coordinate subgroup. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L h a b : ℕ} (Q : Problem.{u,v,w} p)

abbrev Ambient := Q.Marginal × Q.flip.Marginal
abbrev jointMap : Q.Joint →* Q.Ambient := Q.left.prod Q.right

def xBoth : DistribMulAction Q.Ambient Q.X :=
  DistribMulAction.compHom _ (Q.Marginal.subtype.comp (MonoidHom.fst _ _))

def yBoth : DistribMulAction Q.Ambient Q.Y :=
  DistribMulAction.compHom Q.flip.X (Q.flip.Marginal.subtype.comp (MonoidHom.snd _ _))

theorem ambient_base :
    letI := Q.xBoth
    letI := Q.yBoth
    Sims.Base (⊤ : Subgroup Q.Ambient) Q.pairBase := by
  letI := Q.xBoth
  letI := Q.yBoth
  intro g _ h
  apply Prod.ext
  · apply Subtype.ext
    apply AddEquiv.ext
    intro x
    exact congrArg Prod.fst (linear_fixes g h (x,0))
  apply Subtype.ext
  apply AddEquiv.ext
  intro y
  exact congrArg Prod.snd (linear_fixes g h (0,y))

variable (s : Q.Input)

def jointTable : List Q.Ambient :=
  letI := Q.xBoth
  letI := Q.yBoth
  Sims.table Q.pairBase (p^(Q.a+Q.b)) ((s.val.map Q.projection).map Q.jointMap)

def isolated (a : Q.Marginal) : Bool :=
  letI := Q.xBoth
  letI := Q.yBoth
  (Sims.sift Q.pairBase (Q.jointTable s) (a,1)).isNone

theorem isolated_iff (a : Q.Marginal) : Q.isolated s a = true ↔
    ∃ g, Q.marginalPair.x g = a ∧ Q.marginalPair.y g = 1 := by
  letI := Q.xBoth
  letI := Q.yBoth
  change Sims.member Q.pairBase (p^(Q.a+Q.b)) (a,(1:Q.flip.Marginal))
    ((s.val.map Q.projection).map Q.jointMap) = true ↔ _
  rw [Sims.decides Q.pair_card.le Q.ambient_base,Sims.project,Q.projection_list,
    ← MonoidHom.range_eq_map]
  constructor
  · rintro ⟨g,e⟩
    exact ⟨g,congrArg Prod.fst e,congrArg Prod.snd e⟩
  rintro ⟨g,x,y⟩
  exact ⟨g,Prod.ext x y⟩

end QIso.Tensor.Problem
