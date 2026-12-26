import Supplement.Alternating.PairBound
import Supplement.ScalarExtension
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Passing to a splitting field for the weight bound

Only an injection of the original module and equality of dimensions
are needed. The choice of basis has no effect on the hypotheses.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Alternating
open Module Finset
universe u v w
variable {G : Type u} [Group G] {D V : Type v} [Field D] [AddCommGroup V] [Module D V]
  {I : Type w} {k : ℕ} {ρ : G →* AddAut V}

def Separate (ρ : G →* AddAut V) (a b : G) : Prop :=
  ∀ v, ρ a (ρ b v - v) = ρ b v - v

theorem bound [Finite V] [Fintype I] (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x)
    (x y : I → G) (per : ∀ i, x i ^ k = 1) (odd : Odd k) (good : (k : D) ≠ 0)
    (comm : ∀ i j, x i * x j = x j * x i)
    (inv : ∀ i, x i * y i = y i * (x i)⁻¹)
    (other : ∀ i j, i ≠ j → x i * y j = y j * x i)
    (motion : ∀ i j, i ≠ j → ¬ Separate ρ (x i) (x j)) :
    (Fintype.card I).choose 2 ≤ finrank D V := by
  letI : FiniteDimensional D V := Module.Finite.of_finite
  let C := AlgebraicClosure D
  let Z := Fin (finrank D V) → C
  let A : ScalarChart D V C Z := ⟨_,(finBasis D V).equivFun,LinearEquiv.refl _ _⟩
  let f := A.extended ρ lin
  have incl (g : G) (v : V) : f g (A.incl v) = A.incl (ρ g v) := A.element_incl ρ lin g v
  have cg : (k : C) ≠ 0 := by
    rw [←map_natCast (algebraMap D C)]
    exact (map_ne_zero (algebraMap D C)).mpr good
  have eval {a b c d : G} (e : a*b = c*d) (v : Z) :
      f a (f b v) = f c (f d v) := by
    rw [←LinearEquiv.mul_apply,←map_mul,e,map_mul,LinearEquiv.mul_apply]
  have hi : (Fintype.card I).choose 2 ≤ finrank C Z := by
    apply pair_bound (fun i => f (x i)) (fun i => f (y i)) _ odd cg
    · exact fun i j => eval (comm i j)
    · intro i z
      rw [←map_inv]
      exact eval (inv i) z
    · exact fun i j h => eval (other i j h)
    · intro i j ne
      have h := motion i j ne
      unfold Separate at h
      push_neg at h
      obtain ⟨v,hv⟩ := h
      refine ⟨A.incl v,?_⟩
      rw [delta_apply,delta_apply,incl,←map_sub,incl,sub_ne_zero]
      exact A.injective.ne hv
    intro i
    rw [←map_pow,per,map_one]
  simpa only [Z,finrank_pi,Fintype.card_fin] using hi

end QIso.Supplement.Alternating
