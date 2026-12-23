import Quasigroup.FibreDriveService

/-! A structurally decreasing driver for the gluing stage. Both restrictions use the actual lists obtained from projection. Both split children inherit the original rows and their volume bounds. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreDrive
open Glue Glue.Active Glue.Family Finset
universe u
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C : Call V a b O}
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 17500
open FibrePass Short Schreier Gluing.Patch
variable {X : Type u}
variable (t : Input C X n k)
open FibreAction FibreLedger
variable {M : ℕ} (v : Service C X n k M) (D : Frame C M)

def ready {F : Call V a b O} (v : Service F X n k M) {C : Call V a b O} (t : Input C X n k)
    (D : Frame C M) (q : FibreArchive.Path F C n k) (m : C.Ready) : Trace t M v.per true := by
  by_cases pos : 1 < C.activeSize
  · by_cases full : C.A.Full
    · by_cases endCase : entire C.K
      · exact FibreLedger.terminal t m pos full endCase (v.last t D q m full endCase)
      let s := D.A.cut m full
      let l := D.A.right m full t
      let u := ready v (top t s l) (D.top m full pos endCase)
        (q.coarse s pos endCase t l) s.ready_top
      cases e : u.state with
      | none => exact rejected t D s l pos endCase u e
      | some z =>
        obtain ⟨y,L⟩ := z
        let b := fineInput t s l u.toLog y L e
        let w := ready v b (D.bottom m full pos endCase _ _)
          (q.fine s pos endCase _ _) (s.ready_bottom _ _)
        exact accepted t D s l pos endCase u y L e w
    exact restart t v D q m pos full (fun p t' =>
      let E := D.unary p full
      let a := q.axis p full
      start t' v E a (fun r x => ready v x (E.first r) (a.first r) r.available))
  exact FibreLedger.identity t m (le_antisymm (not_lt.mp pos) (show 1 ≤ C.activeSize from Nat.card_pos))
termination_by C.activeSize
decreasing_by
  · exact (children pos endCase).1.2
  · exact (children pos endCase).2.2
  · exact p.decrease full

def run : Trace t M v.per false :=
  let q := FibreArchive.Path.initial C n k
  start t v D q (fun p x => ready v x (D.first p) (q.first p) p.available)

theorem correct : (reply (run t v D).state).Correct C.ok := (run t v D).run.correct

theorem count : (run t v D).nodes ≤ 2 + 6*Nat.log2 C.activeSize := (run t v D).run.count

theorem total (N : ℕ) (x : Nat.card C.G ≤ N) (y : Nat.card C.H ≤ N) :
    (run t v D).calls.sum ≤ (2 + 6*Nat.log2 C.activeSize)*(Nat.log2 N+2) :=
  ((run t v D).paid N x y).trans (Nat.mul_le_mul_right _ ((run t v D).count.trans (count t v D)))

theorem tables (d : ℕ) (r : Room C n d) (l : t.keys.length ≤ d + 2*(n*n^k)) :
    (run t v D).cost ≤ (2 + 6*Nat.log2 C.activeSize) * allowance n k M d :=
  ((run t v D).paidTables d r l).trans (Nat.mul_le_mul_right _ (count t v D))

theorem links :
    (run t v D).links ≤ (2 + 6*Nat.log2 C.activeSize) * v.per :=
  (run t v D).paidLinks.trans (Nat.mul_le_mul_right _ (count t v D))

end QIso.FibreDrive

