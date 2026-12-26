import Quasigroup.LeastAction

/-!
# The faithful action at the minimum index

The kernel of the coset action cannot be the whole simple group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index
open Overlap Subgroup
universe v

theorem least (T : Type v) [Group T] [Finite T] [IsSimpleGroup T] :
    ∃ (X : Type v) (_ : Finite X) (ρ : T →* Equiv.Perm X),
      Function.Injective ρ ∧ Nat.card X = leastIndex T := by
  obtain ⟨U,h,n⟩ := attained T
  let f := MulAction.toPermHom T (T ⧸ U)
  refine ⟨T ⧸ U,inferInstance,f,?_,n⟩
  apply (Factors.simple_dichotomy f).resolve_right
  intro k
  apply h
  apply top_unique
  intro g _
  have e : (QuotientGroup.mk (g * 1) : T ⧸ U) = QuotientGroup.mk 1 :=
    DFunLike.congr_fun (k g) (QuotientGroup.mk 1)
  simpa using QuotientGroup.eq.mp e.symm

end QIso.Supplement.Index
