import Quasigroup.DivisionPlan
import Quasigroup.StateUnion

/-! Local transport constraints. The ternary law expresses
composition through a common target. It is needed on every
invariant sublist, with the current coset allowed to vary. -/
set_option autoImplicit false
namespace QIso.Soluble
open Short Schreier Finset
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
open Glue

def Local (P : X → G → Prop) :=
  ∀ (x : X) (a b c : G), P x c → P (b⁻¹ • c • x) b →
    P (b⁻¹ • c • x) a → P x (a*b⁻¹*c)

def Matches (P : X → G → Prop) (U : List X) (g : G) := ∀ x ∈ U, P x g

def GoalAt (P : X → G → Prop) (u : G) (S : List G) (U : List X) (g : G) :=
  g ∈ coset u (groupOf S) ∧ Matches P U g

def rights (A : G → Prop) : Subgroup G where
  carrier := {h | ∀ g, A g ↔ A (g*h)}
  one_mem' := fun _ => by rw [mul_one]
  mul_mem' := fun {g h} p q x => by rw [←mul_assoc]; exact (p x).trans (q _)
  inv_mem' := fun {g} p x => by simpa only [inv_mul_cancel_right] using (p (x*g⁻¹)).symm

def ternary (A : G → Prop) (h : ∀ a b c, A a → A b → A c → A (a*b⁻¹*c)) : Goal G where
  source := rights A
  accepts := A
  cosets u hu g := by
    constructor
    · intro hg t
      rw [←mul_assoc]
      refine ⟨fun ht => h _ _ _ ht hu hg,fun ht => ?_⟩
      simpa only [mul_inv_cancel_right,inv_mul_cancel_right] using h _ _ _ ht hg hu
    intro m
    simpa only [mul_inv_cancel_left] using (m u).mp hu

variable {P : X → G → Prop} {S : List G} {U : List X} [DecidableEq X]

theorem compose (task : Local P) (inv : Invariant S U.toFinset) (u : G)
    (a b c : G) (ha : GoalAt P u S U a) (hb : GoalAt P u S U b) (hc : GoalAt P u S U c) :
    GoalAt P u S U (a*b⁻¹*c) := by
  have m : b⁻¹*c ∈ groupOf S := (Records.change_rep _ _ hb.1 _).mp hc.1
  have n : u⁻¹*a ∈ groupOf S := ha.1
  constructor
  · change u⁻¹*(a*b⁻¹*c) ∈ groupOf S
    rw [mul_assoc,←mul_assoc u⁻¹]
    exact (groupOf S).mul_mem n m
  intro x h
  have j := List.mem_toFinset.mp (inv _ m x (List.mem_toFinset.mpr h))
  rw [mul_smul] at j
  exact task x a b c (hc.2 x h) (hb.2 _ j) (ha.2 _ j)

omit [DecidableEq X] [MulAction G X] in
theorem narrow {u r : G} {T : List G}
    (inside : ∀ g ∈ coset r (groupOf T), g ∈ coset u (groupOf S)) :
    groupOf T ≤ groupOf S := by
  have hr := inside r (mem_coset.mpr ⟨1,(groupOf T).one_mem,mul_one _⟩)
  intro g h
  have a := (Records.change_rep u S hr (r*g)).mp (inside _ (mem_coset.mpr ⟨g,h,rfl⟩))
  rwa [inv_mul_cancel_left] at a

omit [DecidableEq X] in
theorem colors_local {C : Type w} (c d : X → C) : Local (fun x (g : G) => c x = d (g • x)) := by
  intro x a b t h j k
  rw [smul_inv_smul] at j
  rw [mul_smul,mul_smul,←k,j,h]

end QIso.Soluble
