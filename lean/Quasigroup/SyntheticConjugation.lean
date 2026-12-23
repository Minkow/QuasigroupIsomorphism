import Quasigroup.SyntheticScalars

/-! The scalar ring is a division ring. Conjugation by a dilatation acts as a scalar on the translation group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Synthetic
open Finset Rank

variable {P : Space} {a b c d e f g u v w x y z : P.X} {S T : Finset P.X}
variable {h : Horizon P} {i j k l o r s t i' j' k' l' o' r' s' t' : Pt h}
  {p q : Dir h}
variable {F G J : Equiv.Perm (Pt h)}

namespace Vec
variable {U V W : Vec h}

instance division (h : Horizon P) : DivisionRing (K h) := by
  haveI : Nontrivial (K h) := by
    obtain ⟨V,e⟩ := exists_ne (0 : Vec h)
    exact ⟨1,0,fun s => e (congrArg (fun f : K h => f.val V) s)⟩
  letI := Fintype.ofFinite (K h)
  letI := NoZeroDivisors.to_isDomain (K h)
  exact Fintype.divisionRingOfIsDomain (K h)

instance module (h : Horizon P) : Module (K h) (Vec h) :=
  Module.compHom _ (scalars h).subtype

theorem scale (A : K h) (u : Parallel p U) : Parallel p (A • U) := A.property u

theorem along_conj (d : Dilates F) (u : Parallel p U) :
    Along p (F * act U * F⁻¹) := by
  intro i
  have w := d.line (show On (F⁻¹ i).val p.val (act U (F⁻¹ i)).val from u _)
  rwa [Equiv.Perm.apply_inv_self] at w

def conjugate (d : Dilates F) (U : Vec h) : Vec h :=
  Additive.ofMul ⟨F * act U * F⁻¹,d.mul (dilation U) |>.mul d.inv,by
    obtain ⟨p,t⟩ := some_dir U
    exact ⟨p,along_conj d t⟩⟩

theorem conj_act (d : Dilates F) (U : Vec h) :
    act (conjugate d U) = F * act U * F⁻¹ := rfl

def scalar (d : Dilates F) : K h := by
  refine ⟨⟨⟨conjugate d,?_⟩,?_⟩,fun _ _ y => along_conj d y⟩
  · apply act_inj h
    rw [conj_act,zero_act,mul_one,mul_inv_cancel]
  intro U V
  apply act_inj h
  change act (conjugate d (U+V)) = act (conjugate d U + conjugate d V)
  rw [conj_act,add_act,add_act,conj_act,conj_act]
  group

theorem at_center (d : Dilates F) (t : F o = o) (U : Vec h) :
    evalAt o (scalar d • U) = F (evalAt o U) := by
  have z := Equiv.Perm.inv_apply_self F o
  rw [t] at z
  change F (act U (F⁻¹ o)) = F (act U o)
  rw [z]

end Vec

end QIso.Geometry.Synthetic

