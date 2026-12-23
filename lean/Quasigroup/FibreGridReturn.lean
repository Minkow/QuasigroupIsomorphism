import Quasigroup.FibreGridRepeat

/-! The final result is a short, charged projected state. The stopping round is the predetermined cardinality bound from the fixed-base theorem. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreGrid
open Short Schreier Glue Equiv Consistency Records Sweep FibreLink FibreMeter
universe u
variable {G I X : Type u} [Group G] {b : ℝ}
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 19500
set_option synthInstance.maxHeartbeats 370000
open FibreNode FibreAction Glue.Active
variable {H J : Type u} [Group H] {K : I → Type u} [∀ i, Group (K i)]
    {π : H →* G} (D : Extension K π) (B : Extension.Tests π J)
    [Fintype I] (F : SimpleBuild K) [Finite X]
    {M : Route (F.flat D) (FibreNode.nonab F) X}
    {l : Limits} {r : Rate} [Finite G] {p : ℝ}

structure Reply (S : Set G) (price : ℝ) extends FibreLeaf.Small S where
  spent : ℕ
  paid : (spent:ℝ) ≤ price

def project (A : Board G) (faithful : A.Based)
    (E : Engine π.range F.Index X l r b)
    (start : Page B M 0 p) (d : ℕ) :
    Reply (F.projection D B d) (Engine.total p F.Index X l r d) := by
  let u := E.compute start d
  let s := Sims.push π.range.subtype u.state
  have e : (reply s).Correct (fun g => g ∈ π.range ∧ (FibreNode.finish F D B d).covers g) :=
    Sims.push_subtype _ (FibreNode.finish F D B d).covers u.ok
  refine ⟨⟨reduce A s,?_,FibreLink.small _ faithful _⟩,u.spent,u.paid⟩
  intro g
  exact (FibreNode.projected B F D d g).trans ((e g).trans
    (Soluble.shrink_eq (member_iff A faithful) s g).symm)

end QIso.FibreGrid

