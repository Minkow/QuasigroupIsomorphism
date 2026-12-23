import Quasigroup.StackCompact
import Quasigroup.CachePacked

/-!
# Adding a color test to a transporter

The action on the positions may have a kernel. For normalized Latin
square queries it will be pulled back from the action on tagged points.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Colors
open Equiv Schreier Short Glue
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X] {Z : Type w}

def Preserves (f h : X → Z) (g : G) : Prop := ∀ x, f x = h (g • x)

def stabilizer (G : Type u) [Group G] [MulAction G X] (f : X → Z) : Subgroup G where
  carrier := {g | Preserves f f g}
  one_mem' x := by rw [one_smul]
  mul_mem' {g h} a b x := by rw [mul_smul,←a,←b]
  inv_mem' {g} a x := by simpa using (a (g⁻¹ • x)).symm

def restrict (F : Goal G) (f h : X → Z) : Goal G where
  source := F.source ⊓ stabilizer G f
  accepts g := F.accepts g ∧ Preserves f h g
  cosets r a g := by
    change _ ↔ r⁻¹*g ∈ F.source ∧ Preserves f f (r⁻¹*g)
    rw [←F.cosets r a.1]
    apply and_congr_right
    intro _
    exact forall_congr' fun x => by rw [a.2 ((r⁻¹*g) • x),←mul_smul,mul_inv_cancel_left]

theorem rejects {F : Goal G} {s : State G} (h : F.Matches s) :
    s = none ↔ ¬ ∃ g, F.accepts g := by
  cases s with
  | none => exact iff_of_true rfl h
  | some a => exact iff_of_false (by simp) (not_not.mpr ⟨a.1,h.1⟩)

variable {α : Type u} [Finite α] {n : ℕ} (e : α ≃ Fin n)

theorem compressed {F : Goal (Perm α)} {s : State (Perm α)} (h : F.Matches s) :
    F.Matches (Sims.Cache.finish e s) := by
  letI := Fintype.ofFinite α
  have all : ∀ a : α, a ∈ Finset.univ.toList := by simp
  rw [Sims.Cache.finish_eq e all]
  apply (Records.matches_iff _ _).mpr
  exact fun g => ((Records.matches_iff _ _).mp h g).trans
    (Soluble.shrink_eq (Sims.faithful all) s g).symm

theorem compression_size {s : State (Perm α)} {r : Perm α} {L : List (Perm α)}
    (h : Sims.Cache.finish e s = some (r,L)) : 2^L.length ≤ Nat.card (groupOf L) := by
  letI := Fintype.ofFinite α
  have all : ∀ a : α, a ∈ Finset.univ.toList := by simp
  rw [Sims.Cache.finish_eq e all] at h
  apply Stack.compact_size all (s := s)
  cases s <;> exact h

end QIso.Supplement.Colors
