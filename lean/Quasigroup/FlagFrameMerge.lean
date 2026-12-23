import Quasigroup.FlagFrameShear

/-! Dropping the shared boundary after fixing the shear map preserves both earlier quotient maps. The implication in the reverse direction chooses exactly the recorded shear. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagFrame
open Carry Wiring Geometry Entropy.Window
universe u v w z
variable {B : Axis.{u}} {m n d : ℕ} {τ : ℝ}
variable {g f : AddAut B.V} {L U : Flat B} {x : B.V}
namespace Slice
variable {D : Slice B}
variable {E : Slice B} (h : D.hi = E.lo) (a : E.axis.V →+ D.axis.V)

include h

theorem merge_quiet_iff : (D.merge E h).Quiet g ↔ D.Quiet g ∧ E.Quiet g ∧ cross D E g = 0 := by
  constructor
  · intro t
    have u (x : B.V) (m : x ∈ E.hi) : g x-x ∈ D.lo := t m
    refine ⟨fun x m => u x (E.lt.le (h ▸ m)),fun x m => h ▸ D.lt.le (u x m),?_⟩
    exact AddMonoidHom.ext fun y => D.vanishes (u _ (E.write_in y))
  rintro ⟨l,r,q⟩ x (m : x ∈ E.hi)
  have a (y : E.axis.V) : g (E.write y)-E.write y ∈ D.lo :=
    (D.read_zero (h.symm ▸ r (E.write_in y))).mp (DFunLike.congr_fun q y)
  have b := l (show x-E.write (E.read x) ∈ D.hi by rw [h]; exact E.residue m)
  rw [map_sub] at b
  change g x-x ∈ D.lo
  convert D.lo.add_mem b (a (E.read x)) using 1
  abel

theorem cross_shear (u : E.Quiet g) :
    cross D E (shear h a * g) = cross D E g + a := by
  apply AddMonoidHom.ext
  intro x
  have e := E.vanishes (u (E.write_in x))
  rw [map_sub,read_write,sub_eq_zero] at e
  change D.read (shift D E a (g (E.write x))-E.write x) =
    D.read (g (E.write x)-E.write x) + a x
  rw [shifts,e,map_sub,map_add,read_write,map_sub]
  abel

theorem merge_exact : (D.merge E h).Quiet ((shear h a)⁻¹*g) ↔
    D.Quiet g ∧ E.Quiet g ∧ cross D E g = a := by
  rw [merge_quiet_iff]
  have e : (shear h a)⁻¹ = shear h (-a) := AddEquiv.ext (fun _ => rfl)
  constructor
  · rintro ⟨u,v,w⟩
    have p : D.Quiet g := by simpa only [mul_inv_cancel_left] using (shear_left h a).mul u
    have q : E.Quiet g := by simpa only [mul_inv_cancel_left] using (shear_right h a).mul v
    rw [e,cross_shear h _ q,← sub_eq_add_neg,sub_eq_zero] at w
    exact ⟨p,q,w⟩
  rintro ⟨u,v,w⟩
  refine ⟨(shear_left h a).inv.mul u,(shear_right h a).inv.mul v,?_⟩
  rw [e,cross_shear h _ v,w,add_neg_cancel]

theorem shear_remote (P : Slice B) (k : P.hi ≤ D.lo ∨ E.hi ≤ P.lo) :
    P.Quiet (shear h a) := by
  intro x m
  rcases k with k|k
  · change shift D E a x - x ∈ _
    rw [quiet_on_lower h a (D.lt.le (k m)),sub_self]
    exact P.lo.zero_mem
  exact k (E.lt.le (shear_move h a x))

end Slice

end QIso.FlagFrame

