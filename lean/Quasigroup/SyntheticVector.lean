import Quasigroup.SyntheticParallelogram

/-! Commutativity on the same direction by an auxiliary translation. Evaluation at any origin identifies the translation group with the affine points. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Synthetic
open Finset Rank

variable {P : Space} {a b c d e f g u v w x y z : P.X} {S T : Finset P.X}
variable {h : Horizon P} {i j k l o r s t i' j' k' l' o' r' s' t' : Pt h}
  {p q : Dir h}
variable {F G J : Equiv.Perm (Pt h)}

theorem translations_commute (F G : translations h) : F * G = G * F := by
  obtain ⟨d,p,a⟩ := F.property
  obtain ⟨e,q,b⟩ := G.property
  apply Subtype.ext
  change F.val * G.val = G.val * F.val
  by_cases n : p = q
  · subst q
    obtain ⟨J,r,z,u,t⟩ := different p
    have f := J.property.1
    obtain ⟨s,m,v⟩ := third_direction z e b f u t
    have w := commute_diff m d a (e.mul f) v
    rw [mul_assoc G.val,← commute_diff z d a f u,← mul_assoc,← mul_assoc] at w
    exact mul_right_cancel w
  exact commute_diff n d a e b

instance groupOfVectors (h : Horizon P) : CommGroup (translations h) where
  mul_comm := translations_commute

abbrev Vec (h : Horizon P) := Additive (translations h)

namespace Vec

variable {u v w : Vec h}

def act (u : Vec h) : Equiv.Perm (Pt h) := u.toMul.val
def Parallel (p : Dir h) (u : Vec h) := Along p (act u)

theorem dilation (u : Vec h) : Dilates (act u) := u.toMul.property.1
theorem some_dir (u : Vec h) : ∃ p, Parallel p u := u.toMul.property.2

@[simp] theorem zero_act (h : Horizon P) : act (0 : Vec h) = 1 := rfl
theorem add_act (u v : Vec h) : act (u+v) = act u * act v := rfl
theorem neg_act (u : Vec h) : act (-u) = (act u)⁻¹ := rfl

theorem act_inj (h : Horizon P) : Function.Injective (act (h := h)) :=
  fun _ _ e => Additive.toMul.injective (Subtype.ext e)

theorem zero_of_fix (z : act u i = i) : u = 0 := by
  obtain ⟨p,y⟩ := some_dir u
  exact act_inj h (Along.fix y (dilation u) z)

theorem regular (i : Pt h) : Function.Bijective (fun u : Vec h => act u i) := by
  constructor
  · intro u v e
    have m : act (-v+u) i = i := by
      change act u i = act v i at e
      rw [add_act,neg_act,Equiv.Perm.mul_apply,e,Equiv.Perm.inv_apply_self]
    exact (neg_add_eq_zero.mp (zero_of_fix m)).symm
  intro j
  by_cases n : i = j
  · exact ⟨0,n⟩
  obtain ⟨_,a⟩ := end_of n
  obtain ⟨T,t,_⟩ := reaches a
  exact ⟨Additive.ofMul T,t⟩

def evalAt (o : Pt h) : Vec h ≃ Pt h := Equiv.ofBijective _ (regular o)

@[simp] theorem at_zero (o : Pt h) : evalAt o 0 = o := rfl

theorem step (o : Pt h) (u v : Vec h) : evalAt o (u+v) = act u (evalAt o v) := rfl

end Vec

end QIso.Geometry.Synthetic

