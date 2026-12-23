import Quasigroup.QuadDiagonal

/-! Work with pairs of a cyclic-valued table and its proposed polarization. Compatibility is a subgroup condition checked by evaluating pairs of points. -/
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
namespace QIso.Fourier
open Finset Shifts
universe u v w t
variable {G : Type u} [AddCommGroup G] [Fintype G]
  {H : Type v} [AddCommGroup H] [Fintype H]
  {n : ℕ} [NeZero n]
namespace Predictor

scoped instance forms : Fintype (Form G) :=
  Fintype.ofInjective (fun f : Form G => (f : G → Dual G)) (fun _ _ h =>
    AddMonoidHom.ext (congrFun h))

abbrev Pair (n : ℕ) (G : Type*) [AddCommGroup G] := (G → ZMod n) × Form G

def defect (f : G → ZMod n) (x y : G) := f (x+y) - f x - f y

def Fits (w : Pair n G) :=
  ∀ x y, primitive n (defect w.1 x y) = w.2 y x

def valid (n : ℕ) [NeZero n] (M : AddSubgroup (Form G)) : AddSubgroup (Pair n G) where
  carrier := {w | w.2 ∈ M ∧ Fits w}
  zero_mem' := ⟨M.zero_mem,by intro x y; simp [defect]⟩
  add_mem' {a b} ha hb := by
    refine ⟨M.add_mem ha.1 hb.1,fun x y => ?_⟩
    have h : defect (a+b).1 x y = defect a.1 x y + defect b.1 x y := by
      simp only [defect,Prod.fst_add,Pi.add_apply]
      abel
    rw [h,AddChar.map_add_eq_mul,ha.2 x y,hb.2 x y]
    rfl
  neg_mem' {a} ha := by
    refine ⟨M.neg_mem ha.1,fun x y => ?_⟩
    have h : defect (-a).1 x y = -defect a.1 x y := by
      simp only [defect,Prod.fst_neg,Pi.neg_apply]
      abel
    rw [h,AddChar.map_neg_eq_inv,ha.2 x y,Prod.snd_neg,
      AddMonoidHom.neg_apply,AddChar.neg_apply,AddChar.map_neg_eq_inv]

variable {w : Pair n G}

def Fits.phase (e : Fits w) : Phase G where
  q x := primitive n (w.1 x)
  B := w.2
  unit x := AddChar.norm_apply _ _
  polar y x := by
    rw [← e x y,← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
    congr 1
    unfold defect
    abel

omit [Fintype G] in
theorem Fits.additive (e : Fits w) (z : w.2 = 0) :
    ∀ x y, w.1 (x+y) = w.1 x + w.1 y := by
  intro x y
  have h := e x y
  rw [z,AddMonoidHom.zero_apply,AddChar.zero_apply,primitive_faithful,defect] at h
  rw [← sub_add_eq_sub_sub,sub_eq_zero] at h
  exact h

end Predictor

end QIso.Fourier

