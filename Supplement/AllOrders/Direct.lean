import Supplement.AllOrders.Output
import Supplement.Trace.Script
import Quasigroup.JoinLength

/-!
# The finite initial range of orders

This is a generic proof for a transporter goal on a finite set. The
predicate test is atomic in this count. Direct comparison is used only
below a fixed threshold. Every candidate has a two-bit terminal tag.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.AllOrders.Direct
open Equiv Short Schreier Glue
variable {A : Type} [Fintype A] {N : ℕ} (F : Goal (Perm A)) (e : A ≃ Fin N)

def choices (A : Type) [Fintype A] := (Finset.univ : Finset (Perm A)).toList

theorem covers (p : Perm A) : p ∈ choices A := by simp [choices]

include e in
theorem choice_count : (choices A).length = N.factorial := by
  rw [choices,Finset.length_toList,Finset.card_univ,←Nat.card_eq_fintype_card,Nat.card_perm,
    Nat.card_congr e,Nat.card_fin]

def attempt (p : Perm A) : State (Perm A) := if F.accepts p then some (p,[]) else none

omit [Fintype A] in
theorem attempt_iff (p g : Perm A) :
    (reply (attempt F p)).denotes g ↔ F.accepts p ∧ p = g := by
  rw [attempt]
  split
  · rename_i h
    change p⁻¹*g ∈ groupOf [] ↔ _
    rw [show groupOf ([] : List (Perm A)) = ⊥ by simp [groupOf],Subgroup.mem_bot,inv_mul_eq_one]
    simp [h]
  · rename_i h
    simp [h,reply,Reply.denotes]

def raw := Records.join ((choices A).map (attempt F))

theorem raw_exact : F.Matches (raw F) := by
  apply (Records.matches_iff _ _).mpr
  apply Records.union_correct
  intro g
  constructor
  · intro t
    exact ⟨_,List.mem_map_of_mem (f := attempt F) (covers g),(attempt_iff F g g).mpr ⟨t,rfl⟩⟩
  rintro ⟨s,m,t⟩
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp m
  obtain ⟨a,rfl⟩ := (attempt_iff F p g).mp t
  exact a

def answer := Sims.Cache.finish e (raw F)

theorem exact_answer : F.Matches (answer F e) :=
  Colors.compressed e (raw_exact F)

include e in
theorem input_size {p : Perm A} {L : List (Perm A)} (h : raw F = some (p,L)) :
    L.length + 1 ≤ N.factorial := by
  have zero (s : State (Perm A)) (m : s ∈ (choices A).map (attempt F))
      (x : Perm A × List (Perm A)) (t : s = some x) : x.2.length ≤ 0 := by
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp m
    unfold attempt at t
    split at t
    · rw [←Option.some.inj t]; exact le_rfl
    contradiction
  have a := Records.join_length _ zero h
  rwa [List.length_map,choice_count e,Nat.mul_one] at a

def read := Trace.sequence (fun p => Trace.terminal (fun _ => false) (attempt F p)) (choices A)

def data := (choices A).flatMap fun p => [false,(attempt F p).isSome]

theorem rejection : Trace.Reads (read F) (data F) (answer F e = none) := by
  apply (Trace.sequence_reads (fun p => Trace.terminal_reads (fun _ => false) (attempt F p))
    (choices A)).iff
  rw [Colors.rejects (exact_answer F e)]
  constructor
  · rintro t ⟨p,h⟩
    have v := t p (covers p) (p,[]) (by simp [attempt,h])
    contradiction
  intro t p _ y m
  have h : ¬ F.accepts p := fun u => t ⟨p,u⟩
  simp [attempt,h] at m

include e in
theorem data_length : (data F).length = 2*N.factorial := by
  rw [←choice_count e,data]
  induction choices A with
  | nil => simp
  | cons p l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,List.length_cons,List.length_cons,
      List.length_nil,ih]
    omega

end QIso.Supplement.AllOrders.Direct
