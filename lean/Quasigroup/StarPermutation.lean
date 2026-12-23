import Quasigroup.FixedNorm

/-! An involution permutes the primitive central idempotents. We
derive the pairing using only the absence of other central
idempotents inside a factor. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.StarBlocks
open Congruence
universe u v w t
variable {I : Type u} [DecidableEq I] (E : I → Type v) [∀ i, Ring (E i)]

def Indecomposable (A : Type*) [Ring A] :=
  ∀ e : A, e*e = e → (∀ a, e*a = a*e) → e ≠ 0 → e = 1

theorem end_ring (K : Type w) [Field K] (V : Type t) [AddCommGroup V] [Module K V]
    [Nontrivial V] : Indecomposable (Module.End K V) := by
  intro e idm cen ne
  let D := Classical.choice (Sesqui.Axis.exists_axis K V)
  obtain ⟨c,rfl⟩ : ∃ c : K, e = c • (1 : Module.End K V) := ⟨_,D.central e cen⟩
  rw [Algebra.smul_mul_assoc,one_mul,smul_smul] at idm
  have z := D.scalar_inj idm
  have nz : c ≠ 0 := fun h => ne (by rw [h,zero_smul])
  have one := mul_left_cancel₀ nz (z.trans (mul_one _).symm)
  rw [one,one_smul]

def block (i : I) : ∀ j, E j := Pi.single i 1

@[simp] theorem at_self (i : I) : block E i i = 1 := Pi.single_eq_same _ _
theorem off {i j : I} (h : j ≠ i) : block E i j = 0 := Pi.single_eq_of_ne h _

theorem idempotent (i : I) : block E i * block E i = block E i := by
  funext j
  by_cases eq : j = i
  · subst j; simp
  rw [Pi.mul_apply,off E eq,zero_mul]

theorem central (i : I) (x : ∀ j, E j) : block E i*x = x*block E i := by
  funext j
  by_cases eq : j = i
  · subst j; simp
  rw [Pi.mul_apply,Pi.mul_apply,off E eq,zero_mul,mul_zero]

variable [StarRing (∀ i, E i)]

theorem value (simple : ∀ j, Indecomposable (E j)) (i j : I)
    (ne : star (block E i) j ≠ 0) : star (block E i) j = 1 := by
  refine simple j _ ?_ ?_ ne
  · have h := congrArg star (idempotent E i)
    rw [star_mul] at h
    exact congrFun h j
  intro y
  have h := congrArg star (central E i (star (Pi.single j y)))
  rw [star_mul,star_mul,star_star] at h
  have t := congrFun h j
  rw [Pi.mul_apply,Pi.mul_apply,Pi.single_eq_same] at t
  exact t.symm

variable [∀ i, Nontrivial (E i)]

theorem nonzero (i : I) : ∃ j, star (block E i) j ≠ 0 := by
  by_contra! h
  have t : star (block E i) = 0 := funext h
  have z : block E i = 0 := by rw [← star_star (block E i),t,star_zero]
  exact one_ne_zero ((at_self E i).symm.trans (congrFun z i))

omit [StarRing (∀ i, E i)] in
theorem injective : Function.Injective (block E) := by
  intro i j e
  by_contra h
  exact one_ne_zero ((at_self E i).symm.trans ((congrFun e i).trans (off E h)))

theorem hit (simple : ∀ j, Indecomposable (E j)) (i j : I)
    (ne : star (block E i) j ≠ 0) : star (block E j) = block E i := by
  have h : block E j * star (block E i) = block E j := by
    funext k
    by_cases e : k = j
    · subst k
      rw [Pi.mul_apply,value E simple i j ne,mul_one]
    rw [Pi.mul_apply,off E e,zero_mul]
  have t := congrArg star h
  rw [star_mul,star_star] at t
  have only (k : I) (hk : k ≠ i) : star (block E j) k = 0 := by
    rw [← t,Pi.mul_apply,off E hk,zero_mul]
  obtain ⟨k,hk⟩ := nonzero E j
  have e : k = i := Classical.byContradiction fun u => hk (only k u)
  subst k
  funext l
  by_cases u : l = i
  · subst l
    rw [value E simple j i hk,at_self]
  rw [only l u,off E u]

end QIso.StarBlocks
