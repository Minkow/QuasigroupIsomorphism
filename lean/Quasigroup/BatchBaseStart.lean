import Quasigroup.BatchBaseSolve

/-! The actual output list generates the whole source subgroup at a successful comparison. A rejected state rules out every base element, even those allowing different witnesses on different rows. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchBase
open Equiv Short Schreier Glue Geometry Outline Carry Clifford
universe u v w t
variable {α β δ : Type u} [Fintype α] [Fintype β] [Fintype δ]
    {P : Table α} {Q : Table β} {M N : Table δ} {H H' : Stage M} {K K' : Stage N}
    {n c k l : ℕ} {R : List Axis.{u}} {ε : ℝ}
set_option maxHeartbeats 5300000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 380000
open Follow
variable {v : Axis.{u}} {W : Type u} [Add W]
    {A : Profile P v.V} {B : Profile Q W} (a : Place A H H') (b : Place B K K')
    (o : Sheet H K) (p : Plan A B (a.gate b o))
variable (w : NameBoard.Ready n c ε) (law : KnownBoard.Laws.{u} c)
    (ambient : Fintype.card δ ≤ n) (room : Carry.volume (v::R) ≤ 2 * Real.logb 2 n)
    (t : PointCode.Record o R (Follow.price n (PrimeCuts.tableZ n ε)))
variable {r : ℕ} (u : NameSeed.Combined A B (a.gate b o) r n) 
    (small : BatchSeed.Cap A.part k) (top : k ≤ PrimeCuts.tableZ n ε ^ 6)
    (ink : Ink δ) (lim : Fintype.card α ≤ 2^l)

variable (i : α → δ) (j : β → δ)
    (q : Pair a b o ink j i p k n c ε)
    (g : p.GroupOf) (f : Perm α) (L : List (p.GroupOf × Perm α))

omit [Fintype δ] in
theorem empty (e : q.state = none) :
    ¬∃ h, p.base.feasible (Outline.source ink i) Q (Outline.target ink j) p.origin h := by
  rintro ⟨h,x⟩
  obtain ⟨u,t⟩ := (p.base.independent Q (Outline.source ink i)
    (Outline.target ink j) p.origin h).mpr x
  have b := (exact a b o p ink j i q h u).mp t
  rw [e] at b
  exact b

omit [Fintype δ] in
theorem present (e : q.state = some ((g,f),L)) :
    p.base.comparisons Q (Outline.source ink i) (Outline.target ink j) p.origin g f ∧
    groupOf L = p.base.single (Outline.source ink i) := by
  have t (x : p.GroupOf) (y : Perm α) := exact a b o p ink j i q x y
  simp only [e] at t
  have r := (t g f).mpr (Sweep.Motion.base _ _)
  refine ⟨r,?_⟩
  ext z
  obtain ⟨u,Y⟩ := z
  have h := (t (g*u) (f*Y)).symm.trans (Family.Base.coset_test r (g*u) (f*Y))
  change (g,f)⁻¹*((g,f)*(u,Y)) ∈ groupOf L ↔
    (g,f)⁻¹*((g,f)*(u,Y)) ∈ p.base.single (Outline.source ink i) at h
  rwa [inv_mul_cancel_left] at h

end QIso.BatchBase

