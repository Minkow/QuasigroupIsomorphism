import Quasigroup.RebuiltRelation

/-! Pointwise comparison of two proposal lists, preserved under flattening and passage to their child views. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Rebuilt
open Equiv Finset Follow Agenda Geometry Carry KnownBoard KnownSweep PrimeCuts
universe u v w t
variable {α : Type u} [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k c : ℕ} {p : Page H} {L : List (Page H)}
  {l : List Axis.{u}} {ε : ℝ}
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 17400
set_option synthInstance.maxHeartbeats 310000

variable {I : Type v} {U : Type w} {V : Type t} {R : U → V → Prop}

theorem along (x : List I) (f : I → U) (g : I → V) (h : ∀ i, R (f i) (g i)) :
    List.Forall₂ R (x.map f) (x.map g) := by
  induction x with
  | nil => exact .nil
  | cons i _ ih => exact .cons (h i) ih

theorem append {x x' : List U} {y y' : List V} (p : List.Forall₂ R x y)
    (q : List.Forall₂ R x' y') : List.Forall₂ R (x ++ x') (y ++ y') := by
  induction p with
  | nil => exact q
  | cons r _ ih => exact .cons r ih

theorem equal_length {x : List U} {y : List V} (h : List.Forall₂ R x y) :
    x.length = y.length := by
  induction h with
  | nil => exact rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem flatten (x : List I) (f : I → List U) (g : I → List V)
    (h : ∀ i, List.Forall₂ R (f i) (g i)) :
    List.Forall₂ R (x.flatMap f) (x.flatMap g) := by
  induction x with
  | nil => exact .nil
  | cons i _ ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact append (h i) ih

theorem forward {x : List U} {y : List V} (h : List.Forall₂ R x y) :
    ∀ a ∈ x, ∃ b ∈ y, R a b := by
  induction h with
  | nil => simp
  | cons r _ ih =>
    intro a e
    rcases List.mem_cons.mp e with rfl|e
    · exact ⟨_,List.mem_cons_self,r⟩
    obtain ⟨b,i,p⟩ := ih a e
    exact ⟨b,List.mem_cons_of_mem _ i,p⟩

theorem reverse {x : List U} {y : List V} (h : List.Forall₂ R x y) :
    ∀ b ∈ y, ∃ a ∈ x, R a b := by
  induction h with
  | nil => simp
  | cons r _ ih =>
    intro b e
    rcases List.mem_cons.mp e with rfl|e
    · exact ⟨_,List.mem_cons_self,r⟩
    obtain ⟨a,i,p⟩ := ih b e
    exact ⟨a,List.mem_cons_of_mem _ i,p⟩

theorem views {x : List (Item D Q l n c ε)} {y : List (Tally.Item D Q)}
    (h : List.Forall₂ Item.Fits x y) :
    List.Forall₂ Replaces (x.map Item.view) (y.map Tally.Item.value) := by
  induction h with
  | nil => exact .nil
  | cons r _ ih => exact .cons r.1 ih

end QIso.Rebuilt

