import Quasigroup.ShiftAction

/-! A pattern consists of a partial set of free rows, their
rotation labels and their shifts. Values on the remaining rows
are irrelevant. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts
universe u v w r s t l
variable {G : Type u} [Group G] {A : Type v} [AddCommGroup A]
  {I : Type w} {R : Type r} [AddCommGroup R] {Z : Type s}

structure Pattern (I : Type w) (R : Type r) (Z : Type s) where
  label : I → Option Z
  time : I → R

namespace Pattern
variable (b : Pattern I R Z)

def live (i : I) := (b.label i).isSome = true

abbrev Open := {i : I // b.live i}

def times (i : b.Open) := b.time i.val

end Pattern
namespace Action
variable (P : Action G I A R) (b c : Pattern I R Z)

def Labels (g : G) := ∀ i, b.label i = c.label (P.perm g i)

def Exact (g : G) :=
  P.Labels b c g ∧ ∀ i, b.live i → c.time (P.perm g i) = b.time i + P.offset g i

def pull (u : G) : Pattern I R Z :=
  ⟨fun i => b.label (P.perm u i),P.move u⁻¹ b.time⟩

theorem pull_time (u : G) (i : I) :
    (P.pull b u).time i = b.time (P.perm u i) - P.offset u i := by
  symm
  rw [sub_eq_iff_eq_add]
  change _ = P.move u⁻¹ b.time i + P.offset u i
  rw [←P.move_apply,←P.move_mul,mul_inv_cancel,P.move_one]

theorem exact_pull (u g : G) :
    P.Exact b c (u*g) ↔ P.Exact b (P.pull c u) g := by
  unfold Exact Labels
  rw [map_mul]
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun _ => ?_
  rw [P.pull_time,Equiv.Perm.mul_apply,P.compose,sub_eq_iff_eq_add,add_assoc]

variable {P b c} {g : G}

theorem Labels.live (h : P.Labels b c g) (i : I) :
    c.live (P.perm g i) ↔ b.live i := by rw [Pattern.live,Pattern.live,h i]

theorem Labels.back (h : P.Labels b c g) : P.Labels c b g⁻¹ := by
  intro i
  simpa only [←Equiv.Perm.mul_apply,←map_mul,mul_inv_cancel,map_one,
    Equiv.Perm.one_apply] using (h (P.perm g⁻¹ i)).symm

theorem Labels.product {a : Pattern I R Z} {u : G} (h : P.Labels b c g)
    (t : P.Labels c a u) : P.Labels b a (u*g) := by
  intro i
  rw [map_mul,Equiv.Perm.mul_apply,h i,t _]

theorem exact_if {u : G} (h : P.Labels b c u) (e : P.Labels b b g) :
    P.Exact b c (u*g) ↔ ∀ i : b.Open, (P.pull c u).time i.val =
      b.time (P.perm g⁻¹ i.val) + P.offset g (P.perm g⁻¹ i.val) := by
  rw [P.exact_pull]
  have l : P.Labels b (P.pull c u) g := fun i => (e i).trans (h _)
  rw [Exact,and_iff_right l]
  constructor
  · intro v i
    have t := v _ ((e.back.live i).mpr i.property)
    simpa only [←Equiv.Perm.mul_apply,←map_mul,mul_inv_cancel,map_one,
      Equiv.Perm.one_apply] using t
  intro v i m
  have t := v ⟨_,(e.live i).mpr m⟩
  simpa only [←Equiv.Perm.mul_apply,←map_mul,inv_mul_cancel,map_one,
    Equiv.Perm.one_apply] using t

end Action
end QIso.Shifts
