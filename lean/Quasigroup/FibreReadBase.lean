import Quasigroup.FibreReadSingle

/-! The outer base comparison uses one row procedure for every matrix cell, including those reached after conjugating a pivot. Both phases query the actual projected subgroup. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreRead
open Equiv Short Schreier Glue Glue.Family Outline BatchWalk Sweep
universe u
variable {α β δ O G : Type u} [Fintype α] [Group O] [Group G]
    {P : Table α} {V : Family P} {a n k c : ℕ} {ε : ℝ}
    {b : V.Names → ℝ} {D : Call V a b O}
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000
open FibreArchive FibreAction FibreScale FibreMeter KnownBoard PrimeCuts Carry
variable [Finite O]
open Clifford FibreLink FibrePass
variable {Q : Table β} {w : Follow.Ink δ} {i : α → δ} {j : β → δ} {e : α ≃ β}
    {m : ℕ} {D C : Call V 3 (fun _ => (k:ℝ)*m) O} (U : Origin D Q w i j e n k)
namespace Provider
variable (p : Provider O n k c ε) (size : Fintype.card α ≤ n)
    (room : m ≤ costLog n) {T : Type u} (t : Input C T n k)
    (A : Frame C (maximum n k)) (q : FibreArchive.Path D C n k)

def group : Support (C.σ.comp C.proj.range.subtype) n k where
  A := A.A.base.pull C.proj.range.subtype
  based := viewed A.A
  width := by
    change A.A.base.degree ≤ _
    have h : A.A.base.degree ≤ maximum n k := (Nat.le_add_right _ _).trans A.paid
    omega
  bound := by
    obtain ⟨h,u⟩ := FibreScale.image p.w size room C
    constructor
    · simp only [Nat.cast_zero,zero_mul,add_zero] at h
      exact h.trans (le_add_of_nonneg_right (by positivity))
    simp only [Nat.cast_zero,zero_mul,add_zero] at u
    exact u.trans (le_add_of_nonneg_right (by positivity))

def basicTask :
    FibreMeter.Task (seen (C := C) .base) (profile p.w.toReady k) (inner n c ε) := by
  let R := basic t A.A q.p
  let B : Support R.π n k := p.group size room A
  let l := FibreLink.uniform (V := V) (k := k) p.w.toReady size room (p.p.order p.w.toReady)
  refine ⟨sizes .base (l.cap C .base),p.item U size B,?_,p.colors B k (by omega)⟩
  intro g L J K y
  exact (and_congr_right fun _ => basic_ok t A.A q.p J K y).trans
    (p.valid U size B g L J K y)

def base :
    Receipt C .base (profile p.w.toReady k) (rate n c ε) := by
  let z := project t A.A .base (p.basicTask U size room t A q)
  refine ⟨z.toSmall,z.spent,z.paid.trans ?_⟩
  unfold FibreMeter.price
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (FibreScale.raise p.w)) (by positivity)

end Provider

end QIso.FibreRead

