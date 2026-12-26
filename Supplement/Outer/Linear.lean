import Supplement.ProjectiveLine.Direct
import Supplement.Outer.Classical

/-!
# The outer series for simple quotients of special linear groups

In dimension two the normalized projective action is already
semilinear. From dimension three on allow one additional step
for duality. These bounds also supply the permutation order proof.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Subgroup Moving
universe v
open Recognition Realization

theorem LinearImage.projective {T : Type v} [Group T] [IsSimpleGroup T]
    (l : LinearImage T) (na : Diagonal.Nonabelian T) :
    ∃ (F : Type v) (_ : Field F) (_ : Finite F) (m : ℕ), 5 ≤ m ∧
      Nonempty (T ≃* Realization.LinearQuotient F (Fin m → F)) := by
  obtain ⟨F,_,_,m,h,f,onto⟩ := l
  exact ⟨F,inferInstance,inferInstance,m,h,(SL.projective na f onto).2⟩

variable {K V : Type v} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]

namespace Outer

theorem ordinary_realizations (p : ℕ) [Fact p.Prime] [CharP K p] (hi : 2 < finrank K V) :
    ∀ a, Realizes (Recognition.Special K V).subtype a := by
  have pe : Separation.Perfect (⊤ : Subgroup (Recognition.Special K V)) := by
    apply perfect_subgroup
    rw [Recognition.Special,special_derived hi]
    exact special_perfect hi
  have gen : Subgroup.closure (linearGenerators K V) = ⊤ :=
    top_unique (fun a _ => linear_case p hi a)
  apply realizes_of_generators gen
  intro a m
  rcases m with ⟨_,h⟩|⟨_,_,h⟩
  · exact Or.inl (h.lift pe)
  exact Or.inr (h.lift pe)

theorem ordinary_series (hi : 2 < finrank K V) :
    derivedSeries (Factors.Out (LinearQuotient K V)) 3 = ⊥ := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI := Implementer.finiteLinear K V
  obtain ⟨p,hp⟩ := CharP.exists K
  letI := hp
  letI := Fintype.ofFinite K
  obtain ⟨_,prime,_⟩ := FiniteField.card K p
  letI : Fact p.Prime := ⟨prime⟩
  exact below_inner 2 (linear_series p (ordinary_realizations p hi)) le_rfl

theorem line_series (dim : finrank K V = 2) (large : 3 < Nat.card K) :
    derivedSeries (Factors.Out (LinearQuotient K V)) 2 = ⊥ := by
  letI := Implementer.finiteLinear K V
  obtain ⟨p,hp⟩ := CharP.exists K
  letI := hp
  letI := Fintype.ofFinite K
  obtain ⟨_,prime,_⟩ := FiniteField.card K p
  letI : Fact p.Prime := ⟨prime⟩
  let T := Recognition.Special K V
  have all : ∀ a ∈ derivedSeries (LinearAut K V) 0, Direct T.subtype a :=
    fun a _ => ProjectiveLine.direct dim large a
  exact below_inner 1 (step (n := 0) (by_closed T ⊤) all (fun _ _ => linear_commutator p)) le_rfl

end Outer

theorem SLImage.solvable {T : Type v} [Group T] [IsSimpleGroup T]
    (l : SLImage T) (na : Diagonal.Nonabelian T) : IsSolvable (Factors.Out T) := by
  obtain ⟨F,_,_,m,h,⟨e⟩⟩ := l.projective na
  apply Outer.transport e.symm
  have z : finrank F (Fin m → F) = m := by rw [finrank_pi,Fintype.card_fin]
  rw [←z] at h
  rcases h with h|⟨d,t⟩
  · exact ⟨3,Outer.ordinary_series h⟩
  exact ⟨2,Outer.line_series d t⟩

end QIso.Supplement
