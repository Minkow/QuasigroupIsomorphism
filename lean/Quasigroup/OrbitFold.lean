import Quasigroup.MarkedScene
import Quasigroup.CircuitDistance

/-! Recover any one entry of a left-associated product from its
output orbit and the other input orbits. Start at a fixed representative
of the base orbit so the same formula handles every length. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset Rank
universe u v
variable {α : Type u} [Fintype α] {Ω : Type v} [DecidableEq Ω]
    {P : Table α} {A : Finset Ω} {s C M k : ℕ} {D : Stable A s}

namespace Rank
variable {Y : Type*} [DecidableEq Y] {R : Rank Y} {S : Finset Y} {L : List Y}

theorem Adds.nodup (g : R.Adds S L) : L.Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons x U ih =>
    exact List.nodup_cons.mpr ⟨fun h => g.out (mem_union_left _ (List.mem_toFinset.mpr h)),ih g.drop⟩

def others (t w : Fin k → Y) (i : Fin k) :=
  (List.ofFn w).toFinset ∪ (List.ofFn t).toFinset.erase (t i)

theorem others_size (t w : Fin k → Y) (i : Fin k) : (others t w i).card+1 ≤ 2*k := by
  have ct : (List.ofFn t).toFinset.card ≤ k := by simpa using (List.ofFn t).toFinset_card_le
  have cw : (List.ofFn w).toFinset.card ≤ k := by simpa using (List.ofFn w).toFinset_card_le
  have lt := card_erase_add_one (show t i ∈ (List.ofFn t).toFinset from
    List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩))
  have := card_union_le (List.ofFn w).toFinset ((List.ofFn t).toFinset.erase (t i))
  unfold others
  omega

def Recovers (R : Rank Y) (k : ℕ) (f : (Fin k → Y) → Ω) :=
  ∀ t w : Fin k → Y, (List.ofFn t).Nodup → f t = f w → ∀ i, R.Has (others t w i) (t i)

end Rank
namespace OrbitRows
variable (H : OrbitRows P D C M) {S : Finset Ω} {a : α} {L : List (↥A)} {x : ↥A}

def repr (x : Ω) := (H.onto x).choose

@[simp] theorem index_repr (x : Ω) : H.index (H.repr x) = x := (H.onto x).choose_spec

def fold (a : α) (L : List (↥A)) := L.foldl (fun t y => P.mul t (H.repr y.val)) a

theorem forward (size : S.card ≤ s) (all : ∀ y ∈ L, y.val ∈ D.F S) (init : H.index a ∈ D.F S) :
    H.index (H.fold a L) ∈ D.F S := by
  induction L generalizing a with
  | nil => exact init
  | cons v L ih =>
    apply ih (a := P.mul a (H.repr v.val)) (fun y h => all y (List.mem_cons_of_mem _ h))
    exact H.prod S size _ _ init (by rw [index_repr]; exact all v (List.mem_cons_self ..))

theorem backward (size : S.card ≤ s) (all : ∀ y ∈ L, y.val ∈ D.F S)
    (last : H.index (H.fold a L) ∈ D.F S) : H.index a ∈ D.F S := by
  induction L generalizing a with
  | nil => exact last
  | cons v L ih =>
    have h := ih (a := P.mul a (H.repr v.val)) (fun y e => all y (List.mem_cons_of_mem _ e)) last
    exact H.left S size _ _ (by rw [index_repr]; exact all v (List.mem_cons_self ..)) h

theorem solve (size : S.card ≤ s) (nd : L.Nodup) (member : x ∈ L)
    (all : ∀ y ∈ L, y ≠ x → y.val ∈ D.F S) (init : H.index a ∈ D.F S)
    (last : H.index (H.fold a L) ∈ D.F S) : x.val ∈ D.F S := by
  obtain ⟨U,V,rfl⟩ := List.append_of_mem member
  obtain ⟨_,tail,sep⟩ := List.nodup_append.mp nd
  have h := H.forward (a := a) (L := U) size (fun y hy =>
    all y (List.mem_append_left _ hy) (sep y hy x (List.mem_cons_self ..))) init
  have t := H.backward (a := P.mul (H.fold a U) (H.repr x.val)) (L := V) size
    (fun y hy => all y (List.mem_append_right _ (List.mem_cons_of_mem _ hy))
      (fun e => tail.notMem (e ▸ hy))) (by
        unfold fold at *
        rw [List.foldl_append] at last
        exact last)
  simpa using H.right S size _ _ h t

def output (t : Fin k → ↥A) := H.index (H.fold (H.repr H.root) (List.ofFn t))

theorem recovery (room : 2*k ≤ s/5) : D.ambient.Recovers k (H.output (k := k)) := by
  intro t w nd eq i
  let T := others t w i
  let S := T.image Subtype.val
  have len : T.card < s/5 := (others_size t w i).trans room
  have cap : S.card ≤ s := card_image_le.trans (by omega)
  have inc (x : ↥A) (hx : x ∈ T) : x.val ∈ D.F S := D.initial cap (mem_image_of_mem _ hx)
  have z : H.index (H.repr H.root) ∈ D.F S := by rw [index_repr]; exact H.unit _ cap
  have other := H.forward (L := List.ofFn w) cap
    (fun y hy => inc _ (mem_union_left _ (List.mem_toFinset.mpr hy))) z
  apply (D.has_iff (Nat.div_le_self s 5) len).mpr
  apply H.solve cap nd (List.mem_ofFn.mpr ⟨i,rfl⟩) _ z
  · exact (show H.output t ∈ D.F S from eq.symm ▸ (show H.output w ∈ D.F S from other))
  exact fun y hy ne => inc _ (mem_union_right _ (mem_erase.mpr ⟨ne,List.mem_toFinset.mpr hy⟩))

end OrbitRows
end QIso.Geometry
