import Supplement.PolarPair.Included

/-!
# Transporting the two signs of roots
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarPair
open Module Submodule Subgroup Recognition Isometry
open Polar hiding step
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z w : V} {t d : K}
  {g h : V ≃ₗ[K] V} {H : Subgroup (V ≃ₗ[K] V)}
open Trim Hyperbolic
variable {n : ℕ} (C : Chart O n) {i j : Fin n}
open Matrix
local notation "SL" => Matrix.SpecialLinearGroup (Fin n) K
open Steinberg BlockTest.Standard
attribute [local instance] naturalAction
variable {A : Matrix.SpecialLinearGroup (Fin n) K} {σ : Equiv.Perm (Fin n)} {f : Fin n → Kˣ}
  {room : 5 ≤ Fintype.card (Fin n)}

omit [Field K] in
theorem send_two {k l : Fin n} (ij : i ≠ j) (kl : k ≠ l) :
    ∃ p : Equiv.Perm (Fin n), p i = k ∧ p j = l := by
  let a := Equiv.swap i k
  have same : a i = k := Equiv.swap_apply_left _ _
  have ne : k ≠ a j := same ▸ a.injective.ne ij
  refine ⟨Equiv.swap (a j) l * a,?_,?_⟩
  · rw [Equiv.Perm.mul_apply,same,Equiv.swap_apply_of_ne_of_ne ne kl]
  rw [Equiv.Perm.mul_apply,Equiv.swap_apply_left]

theorem Roots.unscale_left {c : K} (a : Roots H O (c • x) w) (u : c ≠ 0) :
    Roots H O x w := (a.symm.unscale u).symm

variable {C} {k r : Fin n} (m : ContainsLinear C H) (size : 5 ≤ n)
include m size

theorem all_E (a : Roots H O (E C i) (E C j)) (ij : i ≠ j) (kr : k ≠ r) :
    Roots H O (E C k) (E C r) := by
  obtain ⟨σ,v,w⟩ := send_two ij kr
  have u : 5 ≤ Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  obtain ⟨g,f,z⟩ := LinearPair.lift u K σ
  have h := a.conj (m g) (linear_iso C size g)
  rw [on_E C z,on_E C z,v,w] at h
  exact (h.unscale (f j).ne_zero).unscale_left (f i).ne_zero

theorem all_F (a : Roots H O (F C i) (F C j)) (ij : i ≠ j) (kr : k ≠ r) :
    Roots H O (F C k) (F C r) := by
  obtain ⟨σ,v,w⟩ := send_two ij kr
  have u : 5 ≤ Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  obtain ⟨g,f,z⟩ := LinearPair.lift u K σ
  have h := a.conj (m g) (linear_iso C size g)
  obtain ⟨b,e,z₁⟩ := scaled_F C z i
  obtain ⟨c,d,z₂⟩ := scaled_F C z j
  rw [z₁,z₂,v,w] at h
  exact (h.unscale d).unscale_left e

omit m size in
theorem to_other (ij : i ≠ j) (a : Roots H O (E C i) (E C j))
    (b : Roots H O (F C i) (F C j)) :
    ∃ g ∈ H, g (E C i) = F C j := by
  have u := a 1
  have v := b 1
  rw [one_smul] at u v
  obtain ⟨g,m,h⟩ := u
  obtain ⟨f,l,t⟩ := v
  refine ⟨g*f,H.mul_mem m l,?_⟩
  change g (f (E C i)) = _
  have r := h.slide.fixes (EE C i i) (EE C j i)
  rw [t,step,FE,FE,if_pos rfl,if_neg ij.symm,mul_zero,zero_smul,one_smul,add_zero,
    map_add,r,h,step,EF,EF,if_neg ij,if_pos rfl,zero_smul,zero_add,mul_neg,
    show O.s.σ O.s.η * O.s.η = 1 from cancel O,neg_one_smul]
  abel

end QIso.Supplement.PolarPair
