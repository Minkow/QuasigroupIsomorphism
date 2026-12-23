import Quasigroup.Entropy
import Quasigroup.Selector
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Tactic.Abel

/-!
# The entropy objective on finite abelian groups (§6)

In this file we instantiate the abstract selector with *all* subgroups.
The joint entropy argument uses the actual setoid x ~ y iff X x - X y
lies in the subgroup. Neither transversals nor their choices enter H.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace QIso.Entropy
universe u v
variable {G : Type u} [AddCommGroup G] (A D : AddSubgroup G)

/-- Choose a decomposition of each sum once. The difference between
any two choices is an element of the intersection. -/
def pairEquiv : A × D ≃ ↥(A ⊔ D) × ↥(A ⊓ D) := by
  have decomposes : ∀ j : ↥(A ⊔ D), ∃ a : A, ∃ d : D, (a : G) + (d : G) = j.val :=
    fun j => AddSubgroup.mem_sup'.mp j.property
  choose f g h using decomposes
  let q : A × D → ↥(A ⊔ D) := fun x =>
    ⟨x.1.val + x.2.val, AddSubgroup.mem_sup'.mpr ⟨x.1, x.2, rfl⟩⟩
  have eq (x : A × D) :
      x.1.val - (f (q x)).val = (g (q x)).val - x.2.val := by
    have hq : (f (q x)).val + (g (q x)).val = x.1.val + x.2.val := h _
    rw [sub_eq_sub_iff_add_eq_add]
    exact hq.symm.trans (add_comm _ _)
  let k : A × D → ↥(A ⊓ D) := fun x =>
    ⟨x.1.val - (f (q x)).val, AddSubgroup.mem_inf.mpr
      ⟨A.sub_mem x.1.property (f _).property, by
        rw [eq x]
        exact D.sub_mem (g _).property x.2.property⟩⟩
  let back : ↥(A ⊔ D) × ↥(A ⊓ D) → A × D := fun y =>
    (⟨(f y.1).val + y.2.val, A.add_mem (f y.1).property y.2.property.1⟩,
     ⟨(g y.1).val - y.2.val, D.sub_mem (g y.1).property y.2.property.2⟩)
  refine ⟨fun x => (q x, k x), back, ?_, ?_⟩
  · intro x
    apply Prod.ext
    · apply Subtype.ext
      change (f (q x)).val + (x.1.val - (f (q x)).val) = x.1.val
      abel
    · apply Subtype.ext
      change (g (q x)).val - (x.1.val - (f (q x)).val) = x.2.val
      rw [eq]
      abel
  · intro y
    have hq : q (back y) = y.1 := by
      apply Subtype.ext
      change (f y.1).val + y.2.val + ((g y.1).val - y.2.val) = y.1.val
      rw [← h y.1]
      abel
    refine Prod.ext hq (Subtype.ext ?_)
    change (f y.1).val + y.2.val - (f (q (back y))).val = y.2.val
    rw [hq]
    abel

theorem card_identity :
    Nat.card ↥(A ⊓ D) * Nat.card ↥(A ⊔ D) = Nat.card A * Nat.card D := by
  rw [mul_comm, ← Nat.card_prod, ← Nat.card_prod]
  exact (Nat.card_congr (pairEquiv A D)).symm

def bits : ℝ := Real.logb 2 (Nat.card A)

variable [Finite G]
private theorem order_ne (K : AddSubgroup G) : (Nat.card K : ℝ) ≠ 0 :=
  (Nat.cast_pos.mpr Nat.card_pos).ne'

theorem modular : bits (A ⊓ D) + bits (A ⊔ D) = bits A + bits D := by
  have eq : (Nat.card ↥(A ⊓ D) : ℝ) * Nat.card ↥(A ⊔ D) = (Nat.card A : ℝ) * Nat.card D :=
    by exact_mod_cast card_identity A D
  unfold bits
  rw [← Real.logb_mul (order_ne _) (order_ne _), eq,
    Real.logb_mul (order_ne _) (order_ne _)]

theorem order_strict : StrictMono (fun K : AddSubgroup G => Nat.card K) := by
  intro U W h
  exact lt_of_not_ge (fun c => h.ne (AddSubgroup.eq_of_le_of_card_ge h.le c))

variable {Ω : Type v} [Fintype Ω] (p : Ω → ℝ) (X : Ω → G) (M : ℝ)

def label (K : AddSubgroup G) : Setoid Ω where
  r x y := X x - X y ∈ K
  iseqv := {
    refl := fun x => by simp
    symm := fun {x y} h => by simpa using K.neg_mem h
    trans := fun {x y z} h1 h2 => by simpa using K.add_mem h1 h2
  }

def psi (K : AddSubgroup G) := 2*H p (label X K) + bits K - M

theorem psi_submod (hp : ∀ i, 0 < p i) :
    psi p X M (A ⊓ D) + psi p X M (A ⊔ D) ≤ psi p X M A + psi p X M D := by
  have ih := submodular p (label X A) (label X D) (label X (A ⊓ D))
    (label X (A ⊔ D)) hp (fun _ _ => Iff.rfl)
    (fun _ _ h => AddSubgroup.mem_sup_left h) (fun _ _ h => AddSubgroup.mem_sup_right h)
  unfold psi
  linarith [modular A D]

local instance groups_finite : Finite (AddSubgroup G) :=
  Finite.of_injective (fun K : AddSubgroup G => (K : Set G)) SetLike.coe_injective

/-- A weighted input is allowed and M can be any common additive offset. -/
def allGroups (hp : ∀ i, 0 < p i) : Region (AddSubgroup G) where
  feasible := Set.Finite.toFinset (Set.toFinite (Set.univ : Set (AddSubgroup G)))
  score := psi p X M
  size K := Nat.card K
  strict := order_strict
  meet := (· ⊓ ·)
  join := (· ⊔ ·)
  threshold := psi p X M ⊥
  good := ⟨⊥, by simp, le_rfl⟩
  inter := by intros; simp
  left := by intros; exact le_sup_left
  right := by intros; exact le_sup_right
  submod := fun U _ W _ => psi_submod U W p X M hp
  shorten := fun U _ W _ _ => ⟨U ⊔ W, by simp, le_rfl, fun _ => rfl⟩

/-- Unconditional greatest optimizer over *all* subgroups of a finite
abelian group. This concerns the optimizer, not the running time. -/
theorem greatest (hp : ∀ i, 0 < p i) :
    ∃! A : AddSubgroup G, (∀ D, psi p X M A ≤ psi p X M D) ∧
      ∀ D, (∀ E, psi p X M D ≤ psi p X M E) → D ≤ A := by
  simpa [Region.Greatest, Region.Best, allGroups] using (allGroups p X M hp).unique

end QIso.Entropy
