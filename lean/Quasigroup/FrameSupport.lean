import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.FieldTheory.Finiteness

/-! Counting a common conjugate by an explicit family of pairs of
linear maps. The embedding lands in B, the retraction kills A. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Frame
open Module LinearMap
universe u v w t
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {F : Type w} [AddCommGroup F] [Module k F] {A B : Submodule k V}

abbrev Pair (k : Type u) [Field k] (F : Type w) [AddCommGroup F] [Module k F]
    (V : Type v) [AddCommGroup V] [Module k V] := (F →ₗ[k] V) × (V →ₗ[k] F)

def Valid (a : Pair k F V) := a.2.comp a.1 = LinearMap.id

structure Good (A B : Submodule k V) (a : Pair k F V) : Prop where
  left : Valid a
  into : ∀ x, a.1 x ∈ B
  kills : ∀ x ∈ A, a.2 x = 0

variable [FiniteDimensional k V] [FiniteDimensional k F]

theorem embed (dim : finrank k F ≤ finrank k V) :
    ∃ f : F →ₗ[k] V, Function.Injective f := by
  let Y := Fin (finrank k V - finrank k F) → k
  let g := LinearEquiv.ofFinrankEq (R := k) (F × Y) V (by
    unfold Y
    rw [finrank_prod,finrank_pi,Fintype.card_fin,Nat.add_sub_of_le dim])
  exact ⟨g.toLinearMap.comp (inl k F Y),g.injective.comp inl_injective⟩

theorem outside (A B : Submodule k V) :
    finrank k B ≤ finrank k (LinearMap.range (A.mkQ.comp B.subtype)) + finrank k A := by
  let f := A.mkQ.comp B.subtype
  let g := (B.subtype.comp (ker f).subtype).codRestrict A
    (fun x => (Submodule.Quotient.mk_eq_zero A).mp (mem_ker.mp x.property))
  have inj : Function.Injective g := fun _ _ e =>
    Subtype.ext (Subtype.ext (congrArg (fun z : A => z.val) e))
  exact (f.finrank_range_add_finrank_ker).symm.trans_le (Nat.add_le_add_left
    (finrank_le_finrank_of_injective inj) _)

theorem exists_good (room : finrank k F + finrank k A ≤ finrank k B) :
    ∃ a : Pair k F V, Good A B a := by
  let f := A.mkQ.comp B.subtype
  have d : finrank k F ≤ finrank k (LinearMap.range f) :=
    Nat.le_of_add_le_add_right (room.trans (outside A B))
  obtain ⟨i,inj⟩ := embed d
  obtain ⟨r,sec⟩ := exists_rightInverse_of_surjective f.rangeRestrict f.range_rangeRestrict
  let s := B.subtype.comp (r.comp i)
  have eq : A.mkQ.comp s = (LinearMap.range f).subtype.comp i := by
    ext x
    exact congrArg (fun y : LinearMap.range f => y.val) (DFunLike.congr_fun sec (i x))
  have one : Function.Injective (A.mkQ.comp s) := by
    rw [eq]
    exact (LinearMap.range f).subtype_injective.comp inj
  obtain ⟨t,ht⟩ := exists_leftInverse_of_injective _ (ker_eq_bot.mpr one)
  refine ⟨(s,t.comp A.mkQ),?_,fun x => (r (i x)).property,?_⟩
  · exact ht
  intro x hx
  change t (A.mkQ x) = 0
  rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero A).mpr hx,map_zero]

end QIso.Glue.Frame
