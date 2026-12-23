import Quasigroup.LayerSize
import Quasigroup.OffsetRows
import Quasigroup.RowMotion
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod

/-! A coordinate chart over the actual prime field for the elementary
abelian leaf. Coordinate sizes and all right translates are preserved. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active
open Gluing
universe u v w t
variable {I : Type u} {K : I → Type v} [∀ i, Group (K i)]
    {J : Type w} {strip : J → Finset I} {p : ℕ}

structure Chart (p : ℕ) (K : I → Type v) [∀ i, Group (K i)] where
  E : I → Type v
  [group : ∀ i, AddCommGroup (E i)]
  [module : ∀ i, Module (ZMod p) (E i)]
  e : ∀ i, E i ≃ K i
  plus : ∀ i x y, e i (x+y) = e i x * e i y

attribute [instance] Chart.group Chart.module

namespace Chart

def ofElementary (h : ∀ i, (∀ x y : K i, Commute x y) ∧ (∀ x : K i, x ^ p = 1)) :
    Chart p K := by
  letI : ∀ i, CommGroup (K i) := fun i => ⟨fun x y => (h i).1 x y⟩
  letI : ∀ i, Module (ZMod p) (Additive (K i)) := fun i =>
    AddCommGroup.zmodModule (fun x => (h i).2 x.toMul)
  exact ⟨fun i => Additive (K i),fun _ => Additive.toMul,fun _ _ _ => rfl⟩

def ofLeaf (endCase : entire K) (nz : prime K ≠ 0) : Chart (prime K) K :=
  ofElementary (vector endCase nz).2

variable (c : Chart p K)

instance [∀ i, Finite (K i)] (i : I) : Finite (c.E i) :=
  Finite.of_equiv _ (c.e i).symm

theorem order (i : I) : Nat.card (c.E i) = Nat.card (K i) := Nat.card_congr (c.e i)

theorem zero (i : I) : c.e i 0 = 1 := by
  have eq := c.plus i 0 0
  rw [add_zero] at eq
  exact mul_left_cancel (eq.symm.trans (mul_one _).symm)

theorem neg (i : I) (x : c.E i) : c.e i (-x) = (c.e i x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← c.plus,neg_add_cancel,c.zero])

theorem diff (i : I) (x y : c.E i) : c.e i (x-y) = (c.e i y)⁻¹ * c.e i x := by
  rw [sub_eq_neg_add,c.plus,c.neg]

def encode : Space c.E ≃ (∀ i, K i) := Equiv.piCongrRight c.e

def slot (T : Finset I) : Slice c.E T ≃ Tuple K T :=
  Equiv.piCongrRight fun i : ↥T => c.e i.val

variable (A : System K strip)

def subgroup (j : J) : AddSubgroup (Slice c.E (strip j)) where
  carrier := {x | c.slot (strip j) x ∈ A.rows j}
  zero_mem' := by
    change c.slot (strip j) 0 ∈ A.rows j
    rw [show c.slot (strip j) 0 = 1 from funext fun i => c.zero i.val]
    exact (A.rows j).one_mem
  add_mem' := fun {x y} hx hy => by
    change c.slot (strip j) (x+y) ∈ A.rows j
    rw [show c.slot (strip j) (x+y) = c.slot (strip j) x * c.slot (strip j) y
      from funext fun i => c.plus i.val _ _]
    exact (A.rows j).mul_mem hx hy
  neg_mem' := fun {x} hx => by
    change c.slot (strip j) (-x) ∈ A.rows j
    rw [show c.slot (strip j) (-x) = (c.slot (strip j) x)⁻¹ from funext fun i => c.neg i.val _]
    exact (A.rows j).inv_mem hx

variable [Fact p.Prime]

def equations : Rows (ZMod p) c.E strip where
  legal j := AddSubgroup.toZModSubmodule p (c.subgroup A j)

theorem legal (j : J) (x : Space c.E) :
    Gluing.read (ZMod p) c.E (strip j) x ∈ (c.equations A).legal j ↔
      Active.read K (strip j) (c.encode x) ∈ A.rows j := Iff.rfl

def target (b : System.Offsets K strip) : Space (c.equations A).D :=
  fun j => ((c.equations A).legal j).mkQ ((c.slot (strip j)).symm (b j))

theorem exact (b : System.Offsets K strip) (x : Space c.E) :
    (c.equations A).boundary x = c.target A b ↔ A.accepts b (c.encode x) := by
  unfold target
  rw [Rows.target]
  apply forall_congr'
  intro j
  let T := strip j
  let y := (c.slot T).symm (b j)
  let z := Gluing.read (ZMod p) c.E T x
  change c.slot T (z-y) ∈ A.rows j ↔ (b j)⁻¹ * Active.read K T (c.encode x) ∈ A.rows j
  have h : c.slot T (z-y) = (c.slot T y)⁻¹ * Active.read K T (c.encode x) :=
    funext fun i => c.diff i.val (z i) (y i)
  rw [h,show c.slot T y = b j from Equiv.apply_symm_apply _ _]

theorem feasible (b : System.Offsets K strip) :
    c.target A b ∈ LinearMap.range (c.equations A).boundary ↔ ∃ x, A.accepts b x := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,(c.exact A b x).mp hx⟩
  rintro ⟨x,hx⟩
  obtain ⟨y,rfl⟩ := c.encode.surjective x
  exact ⟨y,(c.exact A b y).mpr hx⟩

end Chart
end QIso.Glue.Active
