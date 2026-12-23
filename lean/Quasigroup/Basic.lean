import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Complete tables, isomorphisms and independent labels

This file proves the algebraic part of §§1 and 3. Everything up to the
finite-closure argument also works on infinite sets. A single carrier is
used for the three labels after identifying each set with an index set.
-/
set_option autoImplicit false
namespace QIso

open Function
universe u v w

/-- A complete Latin table. No associativity, identity or symmetry is assumed. -/
structure Table (α : Type u) where
  mul : α → α → α
  left : ∀ x, Bijective (mul x)
  right : ∀ y, Bijective (fun x => mul x y)

namespace Table
variable {α : Type u} {β : Type v} {γ : Type w}
variable (P : Table α) (Q : Table β) (R : Table γ)

noncomputable def L (a : α) : α ≃ α := Equiv.ofBijective _ (P.left a)
noncomputable def Rgt (b : α) : α ≃ α := Equiv.ofBijective _ (P.right b)

@[simp] theorem L_apply (a x : α) : P.L a x = P.mul a x := rfl
@[simp] theorem Rgt_apply (b x : α) : P.Rgt b x = P.mul x b := rfl
@[simp] theorem solve_left (a x : α) : P.mul a ((P.L a).symm x) = x :=
  (P.L a).apply_symm_apply x
@[simp] theorem solve_right (b x : α) : P.mul ((P.Rgt b).symm x) b = x :=
  (P.Rgt b).apply_symm_apply x
@[simp] theorem recover_left (a x : α) : (P.L a).symm (P.mul a x) = x :=
  (P.L a).symm_apply_apply x
@[simp] theorem recover_right (b x : α) : (P.Rgt b).symm (P.mul x b) = x :=
  (P.Rgt b).symm_apply_apply x

def Iso (e : α ≃ β) : Prop := ∀ x y, e (P.mul x y) = Q.mul (e x) (e y)

def Isotopy (r c s : α ≃ β) : Prop := ∀ x y, s (P.mul x y) = Q.mul (r x) (c y)

theorem iso_id : P.Iso P (Equiv.refl α) := fun _ _ => rfl

theorem iso_trans {e : α ≃ β} {f : β ≃ γ} (he : P.Iso Q e) (hf : Q.Iso R f) :
    P.Iso R (e.trans f) := by
  intro x y
  simp only [Equiv.trans_apply, he x y, hf (e x) (e y)]

theorem iso_symm {e : α ≃ β} (he : P.Iso Q e) : Q.Iso P e.symm := by
  intro x y
  apply e.injective
  rw [Equiv.apply_symm_apply, he, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- If one isomorphism is known, keeping its source group keeps all choices. -/
theorem iso_coset {e : α ≃ β} (he : P.Iso Q e) (f : α ≃ β) :
    P.Iso Q f ↔ ∃ h : Equiv.Perm α, P.Iso P h ∧ h.trans e = f := by
  constructor
  · intro hf
    refine ⟨f.trans e.symm, P.iso_trans Q P hf (P.iso_symm Q he), ?_⟩
    ext x
    simp
  · rintro ⟨h, hh, rfl⟩
    exact P.iso_trans P Q hh he

def aut : Subgroup (Equiv.Perm α) where
  carrier := {h | P.Iso P h}
  one_mem' := P.iso_id
  mul_mem' := fun {_ _} hg hh => P.iso_trans P P hh hg
  inv_mem' := fun {_} hg => P.iso_symm P hg

/-- The principal isotope on symbols based at row a and column b. -/
noncomputable def loop (a b : α) : Table α where
  mul u v := P.mul ((P.Rgt b).symm u) ((P.L a).symm v)
  left _ :=  (P.left _).comp (P.L a).symm.bijective
  right _ :=  (P.right _).comp (P.Rgt b).symm.bijective

@[simp] theorem loop_at (a b x y : α) :
    (P.loop a b).mul (P.mul x b) (P.mul a y) = P.mul x y := by
  simp [loop]

@[simp] theorem loop_one_left (a b x : α) :
    (P.loop a b).mul (P.mul a b) x = x := by simp [loop]

@[simp] theorem loop_one_right (a b x : α) :
    (P.loop a b).mul x (P.mul a b) = x := by simp [loop]

theorem iso_unit {T : Table α} {U : Table β} {e : α ≃ β} {a : α} {b : β}
    (he : T.Iso U e) (ha : ∀ x, T.mul a x = x) (hb : ∀ y, U.mul y b = y) :
    e a = b := by
  have h := he a (e.symm b)
  rw [ha, Equiv.apply_symm_apply, hb] at h
  exact h.symm

theorem iso_of_isotopy {r c s : α ≃ β} (h : P.Isotopy Q r c s) (a b : α) :
    (P.loop a b).Iso (Q.loop (r a) (c b)) s := by
  intro u v
  obtain ⟨x, rfl⟩ := (P.right b).surjective u
  obtain ⟨y, rfl⟩ := (P.left a).surjective v
  rw [loop_at, h, h, h, loop_at]

noncomputable def rowLift (b : α) (b' : β) (s : α ≃ β) : α ≃ β :=
  ((P.Rgt b).trans s).trans (Q.Rgt b').symm

noncomputable def colLift (a : α) (a' : β) (s : α ≃ β) : α ≃ β :=
  ((P.L a).trans s).trans (Q.L a').symm

/-- Equation (3.1), including the prescribed images of the two origins. -/
theorem isotopy_of_iso {a b : α} {a' b' : β} {s : α ≃ β}
    (h : (P.loop a b).Iso (Q.loop a' b') s) :
    P.Isotopy Q (P.rowLift Q b b' s) (P.colLift Q a a' s) s ∧
    P.rowLift Q b b' s a = a' ∧ P.colLift Q a a' s b = b' := by
  have e : s (P.mul a b) = Q.mul a' b' :=
    iso_unit h (P.loop_one_left a b) (Q.loop_one_right a' b')
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    have hxy := h (P.mul x b) (P.mul a y)
    rw [loop_at] at hxy
    exact hxy
  · simp [rowLift, e]
  · simp [colLift, e]

theorem lifts_unique {r c s : α ≃ β} (h : P.Isotopy Q r c s) (a b : α) :
    P.rowLift Q b (c b) s = r ∧ P.colLift Q a (r a) s = c := by
  constructor
  · ext x
    simp [rowLift, h x b]
  · ext y
    simp [colLift, h a y]

/-- Quantifier order matters. The source origins are fixed once. -/
theorem independent_labels (a b : α) (s : α ≃ β) :
    (∃ r c, P.Isotopy Q r c s) ↔
    ∃ a' b', (P.loop a b).Iso (Q.loop a' b') s := by
  constructor
  · rintro ⟨r, c, h⟩
    exact ⟨r a, c b, P.iso_of_isotopy Q h a b⟩
  · rintro ⟨a', b', h⟩
    exact ⟨_, _, (P.isotopy_of_iso Q h).1⟩

/-- A finite subtable has both divisions, even if only product closure
was checked. -/
def Closed (S : Set α) : Prop := ∀ ⦃x y⦄, x ∈ S → y ∈ S → P.mul x y ∈ S

theorem div_closed {S : Set α} (h : P.Closed S) (fin : S.Finite)
    {a b : α} (ha : a ∈ S) (hb : b ∈ S) :
    (P.L a).symm b ∈ S ∧ (P.Rgt a).symm b ∈ S := by
  letI := fin.fintype
  let l : S → S := fun x => ⟨P.mul a x.val, h ha x.property⟩
  let r : S → S := fun x => ⟨P.mul x.val a, h x.property ha⟩
  have il : Injective l := fun _ _ hxy =>
    Subtype.ext ((P.left a).injective (congrArg Subtype.val hxy))
  have ir : Injective r := fun _ _ hxy =>
    Subtype.ext ((P.right a).injective (congrArg Subtype.val hxy))
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective il ⟨b, hb⟩
  obtain ⟨y, hy⟩ := Finite.surjective_of_injective ir ⟨b, hb⟩
  have hx' : P.mul a x.val = b := congrArg Subtype.val hx
  have hy' : P.mul y.val a = b := congrArg Subtype.val hy
  constructor
  · rw [← hx', recover_left]
    exact x.property
  · rw [← hy', recover_right]
    exact y.property

/-- One new point buys at least one bit of growth, including in a
nonassociative table. -/
theorem doubling (S T : Finset α) (hS : P.Closed (S : Set α))
    (hT : P.Closed (T : Set α)) (hst : S ⊆ T) {x : α}
    (hxt : x ∈ T) (hxs : x ∉ S) : 2 * S.card ≤ T.card := by
  classical
  let A := S.image (P.mul x)
  have hs : A ⊆ T := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    exact hT hxt (hst hy)
  have hd : Disjoint S A := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hza
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hza
    have h := (P.div_closed hS (Finset.finite_toSet S) hy hz).2
    rw [recover_right] at h
    exact hxs h
  have hc : A.card = S.card := Finset.card_image_of_injective S (P.left x).injective
  calc
    2 * S.card = (S ∪ A).card := by rw [Finset.card_union_of_disjoint hd, hc, Nat.two_mul]
    _ ≤ T.card := Finset.card_le_card (Finset.union_subset hst hs)

end Table
end QIso
