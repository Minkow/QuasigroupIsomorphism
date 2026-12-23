import Quasigroup.FollowResult
import Quasigroup.StackVisits
import Quasigroup.TallyProgram

/-! Execute the instrumented script to the same depth as the source driver. In the complete run its receipt list has one entry for each vertex with repetitions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow.Tally
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
open Sweep Carry
open Stack
variable (b : Setup α n z s) (t : Terminal P Q) (x : α) (a : ℕ)

def receipts :=
  let I := instrument b t x (agenda P b x)
  (visits (Prod.fst ∘ I) (fuel a n) Node.root).map (Prod.snd ∘ I)

theorem traverses (large : s.a ≤ a) :
    (receipts b t x a).length = (tree b t x a).nodes ∧
      ∀ r, r ∈ receipts b t x a ↔ ∃ X,
        Seen (Node.program b t x (agenda P b x)) .root X ∧
        (instrument b t x (agenda P b x) X).2 = r := by
  have u := (Node.legal b t x (agenda P b x)).sized
  have w : weight (Node.measure (Node.root : Node P Q n z s)) < fuel a n :=
    enough_fuel b.positive b.d_eq large
  simp only [receipts,erasure,List.length_map,List.mem_map,tree]
  exact ⟨u.visits_length (x := .root) w,fun r =>
    exists_congr (fun _ => and_congr_left fun _ => u.visits_iff (x := .root) w)⟩

theorem all_valid :
    ∀ r ∈ receipts b t x a, Valid s n z r := by
  simp only [receipts,erasure]
  intro r e
  obtain ⟨X,u,rfl⟩ := List.mem_map.mp e
  exact valid_at b t x (agenda P b x) (visited u)

def cost := ((receipts b t x a).map Receipt.fee).sum

def calls := (receipts b t x a).flatMap Receipt.log

theorem upper (large : s.a ≤ a) :
    cost b t x a ≤ (tree b t x a).nodes*allowance n z := by
  rw [← (traverses b t x a large).1]
  exact Miller.Count.sum _ _ fun r e => (all_valid b t x a r e).1

theorem calls_length : (calls b t x a).length ≤ cost b t x a := by
  rw [calls,List.length_flatMap]
  exact List.sum_le_sum fun i _ => i.length

theorem calls_valid : ∀ c ∈ calls b t x a, ∃ l : List Axis.{u},
    Registers s n l ∧ priced s l n z c := by
  intro c e
  obtain ⟨r,u,v⟩ := List.mem_flatMap.mp e
  obtain ⟨l,j,k⟩ := (all_valid b t x a r u).2
  exact ⟨l,j,k c v⟩

end QIso.Follow.Tally

