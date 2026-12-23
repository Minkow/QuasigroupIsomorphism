import Quasigroup.VectorSearch

/-! Coordinate support and rank. We will use the same computations
on blocks of an imprimitive space and letters of a deleted module. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CyclicScan
open Module Gluing Short
universe u v w r
variable {F : Type u} [Field F] {I : Type w} {D : Type r} [AddCommGroup D] [Module F D]

def support (F D : Type*) [Field F] [AddCommGroup D] [Module F D] (A : Finset I) :
    Submodule F (I → D) where
  carrier := {x | ∀ i ∉ A, x i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i hi
    rw [Pi.add_apply,hx i hi,hy i hi,zero_add]
  smul_mem' := by
    intro c x hx i hi
    rw [Pi.smul_apply,hx i hi,smul_zero]

variable (F D) (A : Finset I)

def coordinates : support F D A ≃ₗ[F] (↥A → D) where
  toFun x i := x.val i.val
  invFun v := ⟨fun i => if h : i ∈ A then v ⟨i,h⟩ else 0,fun _ h => dif_neg h⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    by_cases h : i ∈ A
    · exact dif_pos h
    exact (dif_neg h).trans (x.property i h).symm
  right_inv v := funext fun i => dif_pos i.property
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rank_coordinates [FiniteDimensional F D] :
    finrank F (↥A → D) = A.card * finrank F D := by
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_coe] using
    (finrank_pi_fintype F (ι := ↥A) (M := fun _ => D))

theorem support_rank [FiniteDimensional F D] :
    finrank F (support F D A) = A.card * finrank F D :=
  (coordinates F D A).finrank_eq.trans (rank_coordinates F D A)

theorem all_rank [Fintype I] [FiniteDimensional F D] :
    finrank F (I → D) = Fintype.card I * finrank F D := by
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul] using
    (finrank_pi_fintype F (ι := I) (M := fun _ => D))

variable {F D}

def transport {V : Type v} [AddCommGroup V] [Module F V] (e : V ≃ₗ[F] (I → D)) :
    (support F D A).comap e.toLinearMap ≃ₗ[F] support F D A where
  toFun x := ⟨e x.val,x.property⟩
  invFun y := ⟨e.symm y.val,by
    change e (e.symm y.val) ∈ support F D A
    rw [e.apply_symm_apply]
    exact y.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv y := Subtype.ext (e.apply_symm_apply _)
  map_add' x y := Subtype.ext (map_add e _ _)
  map_smul' c x := Subtype.ext (map_smul e _ _)

end QIso.CyclicScan
