import Quasigroup.BatchBaseAccess
import Quasigroup.BatchKeysCoset

/-! Run the comparison solver on an actual plan. Its membership oracle, point record, matrix tester and joint subgroup bounds all come from the same retained data. -/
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

variable (j : β → δ) (i : α → δ)

abbrev Pair (p : Plan A B (a.gate b o)) (k n c : ℕ) (ε : ℝ) :=
  BatchKeys.Comparison p.base (sourceTag ink ∘ i) (BatchMove.original Q (targetTag ink ∘ j))
    p.origin k n c ε

def compare : Pair a b o ink j i u.p k n c ε :=
  let lift := access a b o u.p w law ambient room t
  let test := member a b o u.p
  let order := (model a b o u.p law ambient room t).order w
  let m : BatchWalk.Room α n := ⟨w.core.big,carrier a ambient⟩
  BatchKeys.compare u.p.base (sourceTag ink ∘ i) lift m (BatchMove.display u.p) w top order
    test (member_iff a b o u.p) u.keys u.all small
    (BatchMove.original Q (targetTag ink ∘ j)) u.p.origin

omit [Fintype δ] in
theorem exact (q : Pair a b o ink j i p k n c ε) (g : p.GroupOf) (f : Perm α) :
    p.base.comparisons Q (Outline.source ink i) (Outline.target ink j) p.origin g f ↔
      Sweep.Has q.state (g,f) := q.exact (g,f)

end QIso.BatchBase

