import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group

/-!
# A normal complement for selected minimal factors (§7)

We keep either all minimal normal subgroups (p = 0), or those that
are abelian of exponent dividing p. The application uses prime p in
the latter case. The complement argument itself needs no classification
of the simple factors.
-/
set_option autoImplicit false
namespace QIso.Socle
open Subgroup
open scoped Pointwise
universe u v
variable {G : Type u} [Group G] {K : Type v} [Group K] {p : ℕ}
  {A B C : Subgroup G}

structure Atom (A : Subgroup G) : Prop where
  normal : A.Normal
  nonzero : A ≠ ⊥
  minimal : ∀ H : Subgroup G, H.Normal → H ≤ A → H ≠ ⊥ → A ≤ H

theorem Atom.disjoint (a : Atom A) (normal : B.Normal) (notle : ¬ A ≤ B) :
    Disjoint A B := by
  letI := a.normal
  rw [disjoint_iff]
  by_contra h
  exact notle ((a.minimal _ (normal_inf_normal A B) inf_le_left h).trans inf_le_right)

theorem Atom.disjoint_of_ne (a : Atom A) (b : Atom B) (hne : A ≠ B) :
    Disjoint A B := by
  apply a.disjoint b.normal
  intro le
  exact hne (le_antisymm le (b.minimal A a.normal le a.nonzero))

/-- An onto map carries a minimal normal subgroup either to one
or to another minimal normal subgroup. -/
theorem Atom.project (a : Atom A) (f : G →* K) (hf : Function.Surjective f)
    (ne : A.map f ≠ ⊥) : Atom (A.map f) := by
  refine ⟨a.normal.map f hf, ne, ?_⟩
  intro U hU le nonempty
  have hn : A ⊓ U.comap f ≠ ⊥ := by
    intro eq
    apply nonempty
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp (le hy)
    have h : x ∈ A ⊓ U.comap f := ⟨hx, hy⟩
    rw [eq, mem_bot] at h
    rw [h, map_one]
  letI := a.normal
  exact map_le_iff_le_comap.mpr
    ((a.minimal _ (normal_inf_normal _ _) inf_le_left hn).trans inf_le_right)

def Elementary (p : ℕ) (A : Subgroup G) : Prop :=
  p ≠ 0 → (∀ x ∈ A, ∀ y ∈ A, Commute x y) ∧ (∀ x ∈ A, x^p = 1)

def generators (p : ℕ) (G : Type u) [Group G] : Set G :=
  {x | ∃ A : Subgroup G, Atom A ∧ Elementary p A ∧ x ∈ A}

def selected (p : ℕ) (G : Type u) [Group G] : Subgroup G :=
  Subgroup.closure (generators p G)

theorem atom_le (ha : Atom A) (he : Elementary p A) : A ≤ selected p G :=
  fun _ hx => Subgroup.subset_closure (show _ ∈ generators p G from ⟨A, ha, he, hx⟩)

theorem selected_le {H : Subgroup G}
    (h : ∀ A : Subgroup G, Atom A → Elementary p A → A ≤ H) : selected p G ≤ H := by
  apply (Subgroup.closure_le H).mpr
  rintro x ⟨M, hm, he, hx⟩
  exact h M hm he hx

theorem selected_normal : (selected p G).Normal := by
  constructor
  intro x hx g
  change x ∈ Subgroup.closure (generators p G) at hx
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨M, hm, he, hx⟩ := hx
    exact atom_le hm he (hm.normal.conj_mem _ hx g)
  | one => simp
  | mul x y _ _ hx hy =>
    convert (selected p G).mul_mem hx hy using 1
    group
  | inv x _ hx =>
    convert (selected p G).inv_mem hx using 1
    group

private theorem gen_comm (hp : p ≠ 0) {x y : G} (hx : x ∈ generators p G)
    (hy : y ∈ generators p G) : Commute x y := by
  obtain ⟨A, ha, he, hx⟩ := hx
  obtain ⟨B, hb, _, hy⟩ := hy
  by_cases e : A = B
  · subst B
    exact (he hp).1 _ hx _ hy
  · exact commute_of_normal_of_disjoint _ _ ha.normal hb.normal (ha.disjoint_of_ne hb e) _ _ hx hy

theorem selected_elementary : Elementary p (selected p G) := by
  intro hp
  have atom (x : G) (hx : x ∈ generators p G) (y : G) (hy : y ∈ selected p G) :
      Commute x y := by
    change y ∈ closure (generators p G) at hy
    induction hy using Subgroup.closure_induction with
    | mem y hy => exact gen_comm hp hx hy
    | one => exact Commute.one_right _
    | mul _ _ _ _ a b => exact a.mul_right b
    | inv _ _ a => exact a.inv_right
  have comm : ∀ x ∈ selected p G, ∀ y ∈ selected p G, Commute x y := by
    intro x hx y hy
    change x ∈ closure (generators p G) at hx
    induction hx using Subgroup.closure_induction with
    | mem x h => exact atom x h y hy
    | one => exact Commute.one_left _
    | mul _ _ _ _ a b => exact a.mul_left b
    | inv _ _ a => exact a.inv_left
  refine ⟨comm, ?_⟩
  intro x hx
  change x ∈ closure (generators p G) at hx
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨A, _, he, hx⟩ := hx
    exact (he hp).2 _ hx
  | one => simp
  | mul x y hx hy a b => rw [(comm x hx y hy).mul_pow, a, b, one_mul]
  | inv _ _ a => rw [inv_pow, a, inv_one]

theorem factor {x : G} (B C : Subgroup G) [C.Normal] (hx : x ∈ B ⊔ C) :
    ∃ b ∈ B, ∃ c ∈ C, b*c = x := by
  change x ∈ ((B ⊔ C : Subgroup G) : Set G) at hx
  rw [Subgroup.mul_normal] at hx
  exact Set.mem_mul.mp hx

private theorem remains_disjoint (Cnorm : C.Normal)
    (d : Disjoint A B) (dc : Disjoint C (A ⊔ B)) : Disjoint A (B ⊔ C) := by
  apply Subgroup.disjoint_def.mpr
  intro x hx h
  obtain ⟨b, hb, c, hc, eq⟩ := factor B C h
  have hc' : c ∈ A ⊔ B := by
    rw [← inv_mul_cancel_left b c, eq]
    exact (A ⊔ B).mul_mem (mem_sup_right (B.inv_mem hb)) (mem_sup_left hx)
  have e := Subgroup.disjoint_def.mp dc hc hc'
  rw [e, mul_one] at eq
  exact Subgroup.disjoint_def.mp d hx (eq ▸ hb)

local instance subgroupsFinite [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun K : Subgroup G => (K : Set G)) SetLike.coe_injective

theorem atom_inside [Finite G] (normal : A.Normal) (ne : A ≠ ⊥) :
    ∃ M ≤ A, Atom M := by
  let S := {M : Subgroup G | M.Normal ∧ M ≤ A ∧ M ≠ ⊥}
  obtain ⟨M, hm, hmin⟩ := (Set.toFinite S).exists_minimal ⟨A, normal, le_rfl, ne⟩
  obtain ⟨norm, le, nz⟩ := hm
  exact ⟨M, le, norm, nz, fun H hH hle hne => hmin ⟨hH, hle.trans le, hne⟩ hle⟩

/-- Every normal subgroup has a disjoint normal partner whose product
contains the selected socle. The partner can be larger than the socle. -/
theorem complement [Finite G] (p : ℕ) (ha : A.Normal) :
    ∃ B : Subgroup G, B.Normal ∧ Disjoint A B ∧ selected p G ≤ A ⊔ B := by
  let S := {B : Subgroup G | B.Normal ∧ Disjoint A B}
  have ne : S.Nonempty := ⟨⊥, inferInstance, disjoint_bot_right⟩
  obtain ⟨B, hb, maxB⟩ := (Set.toFinite S).exists_maximal ne
  obtain ⟨nb, db⟩ := hb
  refine ⟨B, nb, db, selected_le ?_⟩
  intro C hc _
  by_contra nle
  have dc := hc.disjoint (Subgroup.sup_normal A B) nle
  letI := hc.normal
  have hSC : B ⊔ C ∈ S :=
    ⟨Subgroup.sup_normal _ _, remains_disjoint hc.normal db dc⟩
  have hle := maxB hSC le_sup_left
  exact nle (le_trans (le_trans le_sup_right hle) le_sup_right)

end QIso.Socle
