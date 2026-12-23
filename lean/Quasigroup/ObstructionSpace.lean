import Quasigroup.Radical
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Ring.Opposite

/-! The obstruction space is the image of the fixed part of the
square-zero layer in the additive quotient by traces. Sandwiching
defines an honest right module, including in characteristic two. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence.Layer
open MulOpposite
universe u
variable {R : Type u} [Ring R] [StarRing R] (L : Layer R)

def forms : AddSubgroup R :=
  AddSubgroup.ofSub {z | z ∈ L.J ∧ star z = z}
    ⟨0,L.J.zero_mem,star_zero _⟩ (by
      rintro x ⟨hx,ex⟩ y ⟨hy,ey⟩
      rw [← sub_eq_add_neg]
      exact ⟨L.J.sub_mem hx hy,by rw [star_sub,ex,ey]⟩)

def space : AddSubgroup (R ⧸ L.traces) := L.forms.map L.cls

def point (z : R) (hz : z ∈ L.J) (hs : star z = z) : L.space :=
  ⟨L.cls z,⟨z,⟨hz,hs⟩,rfl⟩⟩

theorem present (q : L.space) :
    ∃ (z : R) (hz : z ∈ L.J) (hs : star z = z), L.point z hz hs = q := by
  obtain ⟨z,hz,h⟩ := q.property
  exact ⟨z,hz.1,hz.2,Subtype.ext h⟩

def repr (q : L.space) : R := (L.present q).choose

theorem read (q : L.space) : L.repr q ∈ L.J ∧ star (L.repr q) = L.repr q ∧
    L.cls (L.repr q) = q.val := by
  obtain ⟨h,t,e⟩ := (L.present q).choose_spec
  exact ⟨h,t,congrArg Subtype.val e⟩

def right (a : R) (q : L.space) : L.space :=
  L.point (sandwich a (L.repr q)) (L.preserve a (L.read q).1 (L.read q).2.1).1
    (L.preserve a (L.read q).1 (L.read q).2.1).2

theorem act (a : R) (q : L.space) (z : R) (e : L.cls z = q.val) :
    (L.right a q).val = L.cls (sandwich a z) :=
  L.well_defined a ((L.read q).2.2.trans e.symm)

theorem right_add (a : R) (q t : L.space) :
    L.right a (q+t) = L.right a q + L.right a t := by
  apply Subtype.ext
  have h : L.cls (L.repr q + L.repr t) = (q+t).val := by
    rw [map_add,(L.read q).2.2,(L.read t).2.2]; rfl
  rw [L.act _ _ _ h,sandwich_add,map_add]
  rfl

theorem right_mul (a b : R) (q : L.space) : L.right (a*b) q = L.right b (L.right a q) := by
  apply Subtype.ext
  exact (L.right_law a b (L.repr q)).symm.trans (L.act b _ (sandwich a (L.repr q)) rfl).symm

theorem sum_right (a b : R) (q : L.space) :
    L.right (a+b) q = L.right a q + L.right b q :=
  Subtype.ext (L.additive a b (L.read q).1 (L.read q).2.1)

instance : Module Rᵐᵒᵖ L.space where
  smul a q := L.right a.unop q
  one_smul q := by
    apply Subtype.ext
    change L.cls (sandwich 1 (L.repr q)) = _
    rw [sandwich_one,(L.read q).2.2]
  mul_smul a b q := L.right_mul b.unop a.unop q
  smul_add a q t := L.right_add a.unop q t
  smul_zero a := by
    apply Subtype.ext
    exact (L.act a.unop 0 0 (map_zero _)).trans (by simp [sandwich])
  add_smul a b q := L.sum_right a.unop b.unop q
  zero_smul q := by
    apply Subtype.ext
    change L.cls (sandwich 0 (L.repr q)) = _
    simp [sandwich]

theorem annihilate (I : TwoSidedIdeal R) (kill : ∀ z ∈ L.J, ∀ t ∈ I, z*t = 0)
    {a b : R} (e : a-b ∈ I) (q : L.space) : L.right a q = L.right b q := by
  have h := L.scalar_mod b (a-b) _ (kill _ (L.read q).1 _ e)
    (L.read q).1 (L.read q).2.1
  rw [add_sub_cancel] at h
  exact Subtype.ext h

end QIso.Congruence.Layer
