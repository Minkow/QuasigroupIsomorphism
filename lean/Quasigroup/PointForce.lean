import Quasigroup.PointTransfer
import Quasigroup.Support

/-! Passing from a point witness to its entire final class.
The same lemma handles arbitrary generation histories. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue
open Finset
universe u v w t a b c
variable {α : Type u} {β : Type v} {γ : Type w} {ι : Type t} {κ : Type a}
    {P : Table α} {Q : Table β} {R : Table γ}

variable {S : Set α} {E : Setoid α} {x y : α}

def block (E : Setoid α) (x : α) := {y | E x y}

theorem here (E : Setoid α) (x : α) : x ∈ block E x := E.refl x

theorem block_eq (e : E x y) : block E x = block E y := by
  ext z
  exact ⟨fun g => E.trans (E.symm e) g,fun g => E.trans e g⟩

theorem Permanent.at_root (p : Permanent S E) (hx : x ∈ S) : block E x = S := Set.ext (p x hx)

def Full (E : Setoid α) (T : Set α) := ∀ x ∈ T, block E x ⊆ T

theorem full_block (E : Setoid α) (x : α) : Full E (block E x) := by
  intro y hy
  exact (block_eq (E := E) (x := x) (y := y) hy).symm.subset

theorem Permanent.full (p : Permanent S E) : Full E S :=
  fun _ h => (p.at_root h).subset

theorem Full.union {A B : Set α} (a : Full E A) (b : Full E B) : Full E (A ∪ B) := by
  intro x hx
  exact hx.elim (fun t => (a x t).trans Set.subset_union_left)
    (fun t => (b x t).trans Set.subset_union_right)

theorem Full.scope (p : Full E S) (J : Finset (Quotient E)) :
    Full E (Glue.scope S (Quotient.mk E) J) := by
  apply p.union
  intro x hx y hy
  change Quotient.mk E y ∈ J
  exact (Quotient.sound (s := E) (a := x) (b := y) hy) ▸ hx

variable [Finite α]
namespace Regular
variable (r : Regular P S E) (p : Permanent S E)
include r p

theorem forces (op : Slot) {T : Set α} (cl : P.Closed T) (has : S ⊆ T)
    (a : block E x ⊆ T) (b : block E y ⊆ T) : block E (Slot.eval P op x y) ⊆ T := by
  by_cases e : Slot.eval P op x y ∈ S
  · exact (p.full _ e).trans has
  intro z hz
  obtain ⟨u,v,g,h,t⟩ := r op x y z e hz
  rw [← t]
  exact Slot.inside cl op (a (E.symm g)) (b (E.symm h))

theorem saturated {A : Set α} (s : S ⊆ A) (h : Full E A) : Full E (P.gen A) := by
  let T := {x | block E x ⊆ P.gen A}
  have cl : P.Closed T := fun _ _ hx hy =>
    r.forces p .product (P.gen_closed _) (s.trans (P.seed _)) hx hy
  exact fun _ e => P.gen_le cl (fun i hi => (h i hi).trans (P.seed _)) e

theorem from_two {A : Set α} (s : S ⊆ A) (h : Full E A)
    (x : α) (hx : x ∈ P.gen A) : block E x ⊆ P.gen A :=
  r.saturated p s h x hx

end Regular
end QIso.Glue
