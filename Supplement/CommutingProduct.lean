import Supplement.TwoSidedDensity

/-!
# The dimension cost of commuting subalgebras

For commuting A and B inside D, with A central simple, independent
columns of A stay independent with coefficients in B. Only the lower
bound on the dimension of D is used.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Matrix
open Module Finset
universe v w t i
variable {K : Type w} [Field K] {R : Type v} [Ring R]
  {D : Type t} [Ring D] {I : Type i} [Fintype I]

theorem operate (ι : R →+* D) (a : I → R) (b : I → D)
    (comm : ∀ x j, ι x * b j = b j * ι x)
    (rel : ∑ j, ι (a j) * b j = 0) (f : AddMonoid.End R) (m : f ∈ bimodule R) :
    ∑ j, ι (f (a j)) * b j = 0 := by
  induction m using Subring.closure_induction generalizing a with
  | mem f h =>
    obtain ⟨u,v,t⟩ := h
    calc
      _ = ι u * (∑ j, ι (a j) * b j) * ι v := by
        rw [mul_sum,sum_mul]
        apply sum_congr rfl
        intro j _
        rw [t,map_mul,map_mul,mul_assoc,comm,mul_assoc,mul_assoc,mul_assoc]
      _ = _ := by rw [rel,mul_zero,zero_mul]
  | zero => simp
  | one => exact rel
  | add f g _ _ h k =>
    change ∑ j, ι (f (a j) + g (a j)) * b j = 0
    rw [show (∑ j, ι (f (a j) + g (a j)) * b j) =
      (∑ j, ι (f (a j)) * b j) + ∑ j, ι (g (a j)) * b j by
        simp only [map_add,add_mul,sum_add_distrib],h a rel,k a rel,zero_add]
  | neg f _ h =>
    change ∑ j, ι (-f (a j)) * b j = 0
    simp only [map_neg,neg_mul,sum_neg_distrib,h a rel,neg_zero]
  | mul f g _ _ h k => exact h (fun j => g (a j)) (k a rel)

theorem independent_columns [Finite R] [Nontrivial R] [Algebra K R]
    (s : Simple R) (z : Central K R)
    (ι : R →+* D) (a : Basis I K R) (b : I → D)
    (comm : ∀ x j, ι x * b j = b j * ι x)
    (rel : ∑ j, ι (a j) * b j = 0) (j : I) : b j = 0 := by
  let f := (LinearMap.toSpanSingleton K R 1).comp (a.coord j)
  have h := operate ι a b comm rel _ (all_maps s z f)
  have e (i : I) : f.toAddMonoidHom (a i) = if i = j then 1 else 0 := by
    change a.coord j (a i) • (1 : R) = _
    rw [Basis.coord_apply,Basis.repr_self_apply]
    split <;> simp
  simpa only [e,apply_ite ι,map_one,map_zero,ite_mul,one_mul,zero_mul,sum_ite_eq',
    mem_univ,if_true] using h

variable [Algebra K D] {A B C : Subalgebra K D}

theorem product_dimension [Finite D] [Nontrivial D]
    (s : Simple A) (z : Central K A) (comm : ∀ a ∈ A, ∀ b ∈ B, a*b = b*a)
    (l : A ≤ C) (r : B ≤ C) :
    finrank K A * finrank K B ≤ finrank K C := by
  letI : FiniteDimensional K A := Module.Finite.of_finite
  letI : FiniteDimensional K B := Module.Finite.of_finite
  letI : FiniteDimensional K C := Module.Finite.of_finite
  let n := finrank K A
  let a := finBasis K A
  let f : (Fin n → B) →ₗ[K] D := {
    toFun b := ∑ j, (a j).val * (b j).val
    map_add' x y := by simp [mul_add,sum_add_distrib]
    map_smul' c x := by simp [smul_sum] }
  let g := f.codRestrict C.toSubmodule (fun x => by
    change ∑ j, (a j).val * (x j).val ∈ C.toSubmodule
    exact C.toSubmodule.sum_mem (fun j _ => C.mul_mem (l (a j).property) (r (x j).property)))
  have inj : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro b h
    funext i
    apply Subtype.ext
    exact independent_columns s z A.val.toRingHom a (fun j => (b j).val)
      (fun x j => comm _ x.property _ (b j).property) (congrArg Subtype.val h) i
  have h := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_pi_fintype,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  exact h

end QIso.Supplement.Matrix
