import Quasigroup.FixedForm

/-! The base answer on a simple component fixed by the involution.
A successful output uses only rank-one generators. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sesqui
open Module
universe u v w
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]

open Congruence
variable [StarRing (End K V)]
namespace WithAdjoint
variable (D : WithAdjoint K V)

def generators := units K V '' D.form.elementary

variable [Finite V] [Finite K]

theorem complete : Subgroup.closure D.generators = Layer.exactGroup (End K V) := by
  rw [generators,← MonoidHom.map_closure,← D.iso_image,← D.form.generate_all]
  rfl

theorem generator_count : D.generators.ncard ≤ Nat.card V * Nat.card K := by
  letI : Finite (V ≃ₗ[K] V) :=
    Finite.of_injective (fun g : V ≃ₗ[K] V => (g : V → V)) (fun _ _ h => LinearEquiv.ext (congrFun h))
  exact (Set.ncard_image_le (Set.toFinite _)).trans D.form.count

def compare (h : End K V) (hs : star h = h) (hu : IsUnit h) :
    Computation (D.twist h hs hu) D.form (finrank K V) :=
  letI : FiniteDimensional K V := Module.Finite.of_finite
  search (D.twist h hs hu) D.form rfl _ (Module.natCard_eq_pow_finrank (K := K) (V := V)).le

omit [Finite V] [Finite K] in
theorem missing {h : End K V} {hs : star h = h} {hu : IsUnit h}
    (no : ¬ Equivalent (D.twist h hs hu) D.form) : ¬∃ u, norm u = h := by
  rintro ⟨u,t⟩
  exact no ⟨Ranks.equiv u,(D.test h hs hu _).mp
    ((congrArg norm (show units K V (Ranks.equiv u) = u from Units.ext rfl)).trans t)⟩

def solve (h : End K V) (hs : star h = h) (hu : IsUnit h) : Answer h :=
  match (D.compare h hs hu).result with
  | .no miss => ⟨.no,reject.mpr (D.missing miss)⟩
  | .yes g ok => ⟨_,accept ((D.test h hs hu g).mpr ok) D.complete⟩

end WithAdjoint

def simple [Nontrivial V] [Finite V] [Finite K] (h : End K V) (hs : star h = h) (hu : IsUnit h) :
    Answer h := (equipped K V).solve h hs hu

end QIso.Sesqui
