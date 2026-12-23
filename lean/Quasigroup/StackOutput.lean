import Quasigroup.StackCoset

/-! A run emits at most one record per leaf, even with insufficient fuel. The merge pays one extra representative difference for every subsequent record. -/
set_option autoImplicit false
namespace QIso.Stack
open Finset
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}

variable {D : Script X Y} {w : X → ℝ} {rel : Y → Z → Prop} {good : X → Z → Prop}
  {x : X} {n k : ℕ}

theorem collect_bound (D : Script X Y) (n : ℕ) (x : X) :
    (collect (run D n x)).length ≤ (run D n x).nodes := by
  induction n generalizing x with
  | zero => simp [run,collect,Search.nodes]
  | succ n ih =>
    rw [run]
    cases D x with
    | stop out => cases out <;> simp [Instruction.expand,collect,Search.nodes]
    | fork k _ c =>
      rw [Instruction.expand,collect,Search.nodes,List.length_flatMap,
        ← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
      exact (sum_le_sum fun i _ => ih (c i)).trans (Nat.le_add_left _ _)

theorem producer {y : Y} (h : (run D n x).accepts y) : ∃ p, D p = .stop (some y) := by
  induction n generalizing x with
  | zero => exact (List.not_mem_nil h).elim
  | succ n ih =>
    rw [run] at h
    cases e : D x with
    | stop out =>
      rw [e,Instruction.expand,Search.accepts] at h
      cases out with
      | none => exact (List.not_mem_nil h).elim
      | some v =>
        obtain rfl := List.mem_singleton.mp h
        exact ⟨x,e⟩
    | fork _ _ c =>
      rw [e,Instruction.expand,Search.accepts] at h
      obtain ⟨i,k⟩ := h
      exact ih k

open Records
variable {G : Type v} [Group G]

theorem gen_length (r : G) (t : List (G × List G)) (m : ℕ) (cap : ∀ y ∈ t, y.2.length ≤ m) :
    (gen r t).length ≤ t.length*(m+1) := by
  induction t with
  | nil => simp [gen]
  | cons y t ih =>
    have u := ih (fun z h => cap z (List.mem_cons_of_mem _ h))
    rw [gen,List.flatMap_cons,List.length_append,List.length_cons,List.length_cons,
      Nat.succ_mul,add_comm _ (m+1)]
    exact Nat.add_le_add (Nat.succ_le_succ (cap y List.mem_cons_self)) u

theorem merged {T : Search (G × List G)} {r : G} {L : List G} (m : ℕ)
    (cap : ∀ y ∈ collect T, y.2.length ≤ m)
    (yes : combine T = some (r,L)) :
    L.length + 1 ≤ (collect T).length*(m+1) := by
  unfold combine join at yes
  have e (l : List (G × List G)) : (l.map some).filterMap id = l := by
    induction l with
    | nil => rfl
    | cons a t ih => simp only [List.map_cons,List.filterMap_cons,id,ih]
  rw [e] at yes
  cases u : collect T with
  | nil => rw [u] at yes; contradiction
  | cons a t =>
    rw [u] at cap yes
    obtain ⟨p,M⟩ := a
    simp only [Option.some.injEq,Prod.mk.injEq] at yes
    obtain ⟨rfl,rfl⟩ := yes
    have b := gen_length p t m (fun y h => cap y (List.mem_cons_of_mem _ h))
    have a : M.length ≤ m := cap _ List.mem_cons_self
    rw [List.length_append,List.length_cons,Nat.succ_mul]
    omega

end QIso.Stack

