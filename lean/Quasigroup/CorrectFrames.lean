import Quasigroup.CorrectPrimitive

/-! Both variables of a linear sample are explicit. Primitive addresses give surjective row maps. Additive changes of coordinates commute with every sample. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Correct
open Finset Distance
universe u v w i j t
variable {m n r T d k : ℕ} [NeZero n]

variable {X : Type u} [AddCommGroup X] [Module (ZMod n) X]
  {Y : Type v} [AddCommGroup Y] [Module (ZMod n) Y]
  {Z : Type w}


def sample (a : Address n r) (B : Fin r → X) := ∑ i, a i • B i

def byAddress (B : Fin r → X) (n : ℕ) [Module (ZMod n) X] : Address n r →+ X :=
  AddMonoidHom.mk' (fun a => sample a B)
    (by intro a b; simp only [sample,Pi.add_apply,add_smul,sum_add_distrib])

def byFrame (a : Address n r) : (Fin r → X) →+ X :=
  AddMonoidHom.mk' (sample a)
    (by intro B C; simp only [sample,Pi.add_apply,smul_add,sum_add_distrib])

omit [NeZero n] in
theorem onto {a : Address n r} (h : Primitive a) :
    Function.Surjective (byFrame (X := X) a) := by
  obtain ⟨b,e⟩ := h
  intro x
  refine ⟨fun i => b i • x,?_⟩
  change (∑ i, a i • b i • x) = x
  simp only [← mul_smul,← sum_smul]
  change (dot a b) • x = x
  rw [e,one_smul]

theorem transport (a : Address n r) (B : Fin r → X) (e : X ≃+ Y) :
    e (sample a B) = sample a (fun i => e (B i)) := by
  rw [sample,sample,map_sum]
  apply sum_congr rfl
  intro i _
  rw [← ZMod.natCast_zmod_val (a i),Nat.cast_smul_eq_nsmul,
    Nat.cast_smul_eq_nsmul,map_nsmul]

omit [NeZero n] in
theorem pull {P : X → Z} (h : Rep n k P) (x : X) (B : Fin r → X) :
    Rep n k (fun a : Address n r => P (x+sample a B)) :=
  h.affine (byAddress B n) x

end QIso.Correct

