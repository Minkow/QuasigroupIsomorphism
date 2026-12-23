import Quasigroup.GreedyScan

/-! When the trial labels come from a true character, the intermediate tables depend only on its restriction to points seen so far. -/
set_option autoImplicit false
namespace QIso.Sampler
open Finset
universe u v w t
open Fourier Fourier.Greedy Shifts
variable {X : Type u} [AddCommGroup X] [DecidableEq X] {m : ℕ} [NeZero m]

def table (f : X →+ ZMod m) : List X → Rows X m
  | [] => {(0,0)}
  | x::l => join (table f l) x (f x)

theorem table_extends (f : X →+ ZMod m) (l : List X) : Extends f (table f l) := by
  induction l with
  | nil => intro u h; rw [table,mem_singleton] at h; rw [h]; exact map_zero _
  | cons x l ih =>
    intro u h
    obtain ⟨t,_,e⟩ := mem_biUnion.mp h
    obtain ⟨y,s,rfl⟩ := mem_image.mp e
    change f (y.1 + t.val • x) = y.2 + t.val • f x
    rw [map_add,map_nsmul,ih y s]

variable [Module (ZMod m) X]

theorem table_ok (f : X →+ ZMod m) (l : List X) : Good (table f l) := by
  induction l with
  | nil =>
    rw [table]
    refine ⟨⟨mem_singleton_self _,?_,?_⟩,?_⟩
    · simp
    · simp
    · intro v h
      rw [mem_singleton] at h
      rw [h]
      exact fun _ => rfl
  | cons x l ih =>
    exact ⟨enlarge _ _ ih.toClosed,
      (test_iff _ _).mp (witness x (table_extends f l))⟩

theorem recorded (f : X →+ ZMod m) {x : X} {l : List X} (h : x ∈ l) :
    (x,f x) ∈ table f l := by
  induction l with
  | nil => exact (List.not_mem_nil h).elim
  | cons u l ih =>
    rcases List.mem_cons.mp h with rfl|e
    · exact new_row _ _ (table_ok _ _).toClosed
    exact extends_rows _ _ (ih e)

omit [Module (ZMod m) X] in
theorem table_congr {f g : X →+ ZMod m} {l : List X} (h : ∀ x ∈ l, f x = g x) :
    table f l = table g l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [table,table,h _ List.mem_cons_self,ih (fun _ e => h _ (List.mem_cons_of_mem _ e))]

theorem unique_table {f g : X →+ ZMod m} {l : List X} (h : Extends f (table g l)) :
    table f l = table g l :=
  table_congr fun _ e => h _ (recorded _ e)

end QIso.Sampler

