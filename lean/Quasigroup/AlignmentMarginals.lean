import Quasigroup.AlignmentKernels
import Quasigroup.CliffordViewModel

/-! Apply the same projective classification premise as in the two-slot solver. Only a perfect common source and equality of central preimages are needed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Alignment
open Subgroup Twins Moving BlockTest Separation
universe u v w z r
variable {G : Type u} [Group G] {A : Type v} [Group A] {B : Type w} [Group B]
  {X : Type z} [AddCommGroup X] {Y : Type r} [AddCommGroup Y] {p : ℕ} [Fact p.Prime]

open Tensor Tensor.Problem Tensor.Problem.NaturalAction Gluing
variable {Q : Problem.{u,v,w} p} {L : Subgroup Q.Marginal}
  {R : Subgroup Q.flip.Marginal}
set_option maxHeartbeats 660000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 120000

theorem compare (law : ProjectiveLaw.{u,v,w} p)
    (a : Large L) (b : Large R)
    {D : Type z} [Group D] (pf : Perfect (⊤ : Subgroup D))
    (f : D →* L) (g : D →* R) (s : Function.Surjective f) (t : Function.Surjective g)
    (e : (center L).comap f = (center R).comap g) :
    Match f g (action L) (action R) p := by
  obtain ⟨α,r⟩ := identify s t e
  have comm := abelian b.positive b.simple
  rcases law Q L R a b α with h|h
  · exact Or.inl (lift f g _ _ pf r comm h)
  exact Or.inr (lift f g _ _ pf r comm h)

abbrev total (Q : Problem.{u,v,w} p) := (⊤ : Subgroup Q.Marginal)
def row (Q : Problem.{u,v,w} p) : Q.G →* total Q :=
  Q.singleMap.codRestrict _ (fun _ => mem_top _)

theorem full (Q : Problem.{u,v,w} p) : Function.Surjective (row Q) := by
  intro x
  obtain ⟨g,e⟩ := (SmallSlot.action Q.G Q.X).rangeRestrict_surjective x.val
  exact ⟨g,Subtype.ext e⟩

theorem row_apply (Q : Problem.{u,v,w} p) (g : Q.G) (x : Q.X) :
    action (total Q) (row Q g) x = g • x := rfl

theorem row_inj (Q : Problem.{u,v,w} p) : Function.Injective (action (total Q)) :=
  Q.Marginal.subtype_injective.comp (total Q).subtype_injective

end QIso.Alignment

