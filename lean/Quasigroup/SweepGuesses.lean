import Quasigroup.SweepMeasured

/-! Pay once for each proposed new image and add the lengths of the branch logs. Merging their records does not take a Cartesian product of the logs. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sweep
open Short Schreier Glue Equiv Finset
universe u v w t
variable {G : Type u} [Group G] {X : Type v} {Y : Type w}
  {r : G} {L : List G} {s : State G}
open Grow
variable {α : Type u} [Fintype α] {A B : Set α}
  {P Q : Table α} {f : Perm α}
open Geometry Follow
variable {S T : Finset α} {H : Stage P} {K : Stage Q}
variable {H' : Stage P} {K' : Stage Q} {o : Sheet H K}
variable {n : ℕ} {J : Type t} [Group J]
namespace Problem
variable (o : Sheet H K) (x : α) (u : P.gen (insert x (H.S : Set α)) = ↑H'.S)
  (K' : Stage Q) (a : Ink α)

variable (h : x ∉ H.S)

def attempt (y : {y // y ∉ K.S}) :=
  ((Run.fromSheet o).attach h y.property).measured u a K'

def guesses : Trace α (State (Perm α)) :=
  let tests := univ.toList.map (attempt o x u K' a h)
  ⟨Records.join (tests.map Trace.value),tests.length,tests.flatMap Trace.log⟩

theorem guesses_eq : (guesses o x u K' a h).value = fresh o x u K' a h := by
  simp only [guesses,fresh,List.map_map]
  apply congrArg Records.join
  apply List.map_congr_left
  exact fun i _ => Run.measured_eq _ _ _ _

theorem guessed (high : Fintype.card α ≤ n) :
    (guesses o x u K' a h).tries ≤ n ∧
      (guesses o x u K' a h).log.length ≤ n*(n+2) := by
  let tests := univ.toList.map (attempt o x u K' a h)
  have count : tests.length ≤ n := by
    unfold tests
    rw [List.length_map,length_toList,card_univ]
    exact (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans high
  have add (L : List (Trace α (State (Perm α))))
      (b : ∀ w ∈ L, w.log.length ≤ n+2) :
      (L.flatMap Trace.log).length ≤ L.length*(n+2) := by
    induction L with
    | nil => simp
    | cons v l ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm _ (n+2)]
      exact Nat.add_le_add (b _ List.mem_cons_self) (ih (fun y m => b _ (List.mem_cons_of_mem _ m)))
  refine ⟨count,(add tests ?_).trans (Nat.mul_le_mul_right _ count)⟩
  intro w t
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp t
  exact (Run.measured_count _ _ _ _ n high).2

theorem guess_groups (b : (Run.fromSheet o).Good J) :
    ∀ c ∈ (guesses o x u K' a h).log, Based J c.input := by
  intro c e
  obtain ⟨t,v,t'⟩ := List.mem_flatMap.mp e
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp v
  exact Run.measured_groups _ _ _ _ (b.attach h y.property) c t'

end Problem

end QIso.Sweep

