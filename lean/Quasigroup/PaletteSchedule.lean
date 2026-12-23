import Quasigroup.PaletteAlternative

/-! The source scan visits a finite list of slot and prefix assignments. It never enumerates subsets of the color dictionary. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Palette
open Finset Plot
universe u v w i j z
variable {s t : Shape.{u}} {B C : Block.{u}} {Y : Type v} [DecidableEq Y]
  {K r W l d : ℕ}

def slots : (s : Shape.{u}) → List (Focus s)
  | [] => []
  | B::s => .here :: (slots s).map (Focus.next (B := B))

theorem indices (p : Focus s) : p ∈ slots s := by
  induction p with
  | here => exact List.mem_cons_self
  | next p ih => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p,ih,rfl⟩)

theorem length_slots : (slots s).length = s.length := by
  induction s with
  | nil => rfl
  | cons B s h => simp only [slots,List.length_cons,List.length_map,h]

structure Job (s : Shape.{u}) where
  pos : Focus s
  initial : pos.Names

def plan (s : Shape.{u}) :=
  (slots s).flatMap fun p => (enumeration p.Names).map (Job.mk p)

theorem scheduled (j : Job s) : j ∈ plan s := by
  obtain ⟨p,x⟩ := j
  exact List.mem_flatMap.mpr ⟨p,indices p,List.mem_map.mpr ⟨x,all _ x,rfl⟩⟩

theorem work (v : Small s d) : (plan s).length ≤ s.length*2^(d*s.length) := by
  have h (L : List (Focus s)) :
      (L.flatMap fun p => (enumeration p.Names).map (Job.mk p)).length ≤
        L.length*2^(d*s.length) := by
    induction L with
    | nil => simp
    | cons p L ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,entries,
        List.length_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add ih ((labels_count p v).trans
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ p.depth_lt.le)))
  simpa only [length_slots,plan] using h (slots s)

def check (W l : ℕ) (f : Cell s → Y) (j : Job s) :=
  inspect (j.pos.table f j.initial) (enumeration _) (cutoff W (l+j.pos.depth))

def first (W l : ℕ) (f : Cell s → Y) :=
  (plan s).find? fun j => (check W l f j).isSome

theorem returned {f : Cell s → Y} {j : Job s} (e : first W l f = some j) :
    ∃ z : Failure W l f, z.pos = j.pos := by
  have y := List.find?_some e
  obtain ⟨D,v⟩ := Option.isSome_iff_exists.mp y
  exact ⟨⟨j.pos,j.initial,D,v⟩,rfl⟩

theorem clear {f : Cell s → Y} : first W l f = none ↔ Passed W l f := by
  rw [first,List.find?_eq_none]
  constructor
  · intro u p x
    have y := u ⟨p,x⟩ (scheduled _)
    apply (exact_test _ (enumeration _) (all _)).mp
    exact Option.not_isSome_iff_eq_none.mp y
  intro ok j _ v
  have e : check W l f j = none := (exact_test _ _ (all _)).mpr (ok j.pos j.initial)
  rw [e] at v
  contradiction

end QIso.Palette

