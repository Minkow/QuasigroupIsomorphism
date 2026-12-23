import Quasigroup.NameBoardGuard

/-! The bounded-domain oracle is total. It accepts lists with repetitions and builds a board only after the two list tests pass. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameBoard
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts Tensor.Problem Shifts
universe u v w t
variable {G : Type u} [Group G] {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 4600000
set_option synthInstance.maxSize 17500
set_option synthInstance.maxHeartbeats 350000
open Factors AxisLift
variable {l : List Axis.{u}}
variable [Finite G] (a : Model G l n) (w : Ready n c ε) (law : Laws.{u} c)
variable {X : Type u} [MulAction G X]

variable [DecidableEq X] (S : List G) (D : List X) (f h : X → Bool)

def bounded (inv : Records.Stable S D) (size : D.length ≤ limit n ε) : Shot G n c ε := by
  letI := part S D inv
  let b := Board.number (fun x : ↥D.toFinset => f x.val)
    (fun x : ↥D.toFinset => h x.val) (groupOf S)
  exact ask a w law 1 S b ((part_size D).trans size)

theorem bounded_ok (inv : Records.Stable S D) (size : D.length ≤ limit n ε) :
    (reply (bounded a w law S D f h inv size).state).Correct (Records.Color S D f h) := by
  letI := part S D inv
  let b := Board.number (fun x : ↥D.toFinset => f x.val)
    (fun x : ↥D.toFinset => h x.val) (groupOf S)
  let P := fun g : G => ∀ x ∈ D, f x = h (g • x)
  have e (g : groupOf S) : b.Match g ↔ P (1*g.val) := by
    rw [one_mul]
    unfold b
    rw [Board.equal]
    exact ⟨fun d x m => d ⟨x,List.mem_toFinset.mpr m⟩,
      fun d x => d x.val (List.mem_toFinset.mp x.property)⟩
  intro g
  have q := ask_iff a w law 1 S b ((part_size D).trans size) P e g
  simpa only [Records.Color,coset,Set.mem_setOf_eq,inv_one,one_mul] using q

def colors : Shot G n c ε :=
  if p : check S D = true ∧ D.length ≤ limit n ε then
    bounded a w law S D f h ((check_iff S D).mp p.1) p.2
  else zero G n c ε

theorem colors_ok (inv : Records.Stable S D) (size : D.length ≤ limit n ε) :
    (reply (colors a w law S D f h).state).Correct (Records.Color S D f h) := by
  rw [colors,dif_pos (And.intro ((check_iff S D).mpr inv) size)]
  exact bounded_ok a w law S D f h inv size

end QIso.NameBoard

