import Quasigroup.SliceLiftSingle

/-! A nonidentity block with one spare coordinate normally generates the special linear group. Two commutators suffice to produce a unit transvection. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisWitness
open Subgroup Separation Cross Matrix BlockTest SliceLift
universe u v w
variable {G H W : Type u} [Group G] [Group H] [Group W] {p l q a : ℕ}
    [Fact p.Prime] [Fact l.Prime] {N : Type w} [Fintype N] [DecidableEq N]
    {K : Type v} [Field K] [CharP K l] (f : H →* G)
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 12400
set_option synthInstance.maxHeartbeats 190000

omit [Fact p.Prime] [Fact l.Prime] [CharP K l] in
theorem block {x : SpecialLinearGroup N K} {B : Set N} {o : N}
    (inside : Inside B x) (nontrivial : x ≠ 1) (spare : o ∉ B)
    {J : Subgroup (SpecialLinearGroup N K)} [J.Normal] (member : x ∈ J) : J = ⊤ := by
  let d : DisjointTests (fun _ : Unit => x) (fun _ => B) o :=
    ⟨fun _ => inside,fun _ => spare,fun _ => nontrivial,fun _ _ h => (h rfl).elim⟩
  obtain ⟨v,r,e,t,b,g,h,_,_,y⟩ := d.common ()
  apply normal_move e t b
  rw [←y ()]
  exact commutator_le_left J ⊤ (commutator_mem_commutator
    (commutator_le_left J ⊤ (commutator_mem_commutator member (mem_top (g ())))) (mem_top (h ())))

omit [Fact p.Prime] [Fact l.Prime] [CharP K l] in
theorem force {L : Type*} [Group L] (π : H →* W) [IsSolvable π.ker]
    (sur : Function.Surjective π) (pf : Perfect (⊤ : Subgroup H))
    (F : SpecialLinearGroup N K →* W) (gen : GeneratesNormally F)
    {x : SpecialLinearGroup N K} {B : Set N} {o : N}
    (inside : Inside B x) (nontrivial : x ≠ 1) (spare : o ∉ B)
    {y : H} (lift : π y = F x) (ρ : H →* L) (kill : y ∈ ρ.ker) : ρ.ker = ⊤ := by
  haveI := (inferInstance : ρ.ker.Normal).map π sur
  have all := block inside nontrivial spare
    (show x ∈ (ρ.ker.map π).comap F from ⟨y,kill,lift⟩)
  have full : F.range ≤ ρ.ker.map π := by
    rintro _ ⟨g,rfl⟩
    exact (show g ∈ (ρ.ker.map π).comap F by rw [all]; trivial)
  haveI := SliceLift.silent π ρ (gen _ inferInstance full)
  exact dies ρ pf

end QIso.AxisWitness

