import Quasigroup.StarComponents
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The general linear group for an exchanged component. The list
of all diagonal matrices already fits the single-vector budget. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.StarBlocks.Linear
open Matrix Module
universe u
variable (K : Type u) [Field K] (m : ℕ)

abbrev Square := Matrix (Fin m) (Fin m) K

def codes : Set (Square K m)ˣ :=
  {g | (∃ d : Fin m → K, g.val = diagonal d) ∨
    ∃ t : TransvectionStruct (Fin m) K, g.val = t.toMatrix}

theorem all : Subgroup.closure (codes K m) = ⊤ := by
  apply top_unique
  intro x _
  let P := fun A : Square K m =>
    ∃ u ∈ Subgroup.closure (codes K m), u.val = A
  have h : P x.val := by
    apply diagonal_transvection_induction_of_det_ne_zero P x.val (isUnits_det_units x).ne_zero
    · intro d ne
      obtain ⟨u,hu⟩ := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ne)
      exact ⟨u,Subgroup.subset_closure (Or.inl ⟨d,hu⟩),hu⟩
    · intro t
      obtain ⟨u,hu⟩ := (isUnit_iff_isUnit_det t.toMatrix).mpr (by rw [t.det]; exact isUnit_one)
      exact ⟨u,Subgroup.subset_closure (Or.inr ⟨t,hu⟩),hu⟩
    rintro _ _ _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨a*b,Subgroup.mul_mem _ ha hb,rfl⟩
  obtain ⟨u,hu,e⟩ := h
  exact (Units.ext e) ▸ hu

abbrev transport : (Square K m)ˣ ≃* (End K (Fin m → K))ˣ :=
  Units.mapEquiv Matrix.toLinAlgEquiv'.toRingEquiv.toMulEquiv

def generators := transport K m '' codes K m

theorem full : Subgroup.closure (generators K m) = ⊤ := by
  change Subgroup.closure ((transport K m).toMonoidHom '' codes K m) = ⊤
  rw [← MonoidHom.map_closure,all]
  exact Subgroup.map_top_of_surjective _ (transport K m).surjective

theorem range_size {X Y : Type*} [Finite X] (f : X → Y) :
    (Set.range f).ncard ≤ Nat.card X := by
  rw [← Set.image_univ]
  exact (Set.ncard_image_le (Set.toFinite _)).trans (by rw [Set.ncard_univ])

theorem count [Finite K] :
    (generators K m).ncard ≤ Nat.card K ^ m + m * m * Nat.card K := by
  let d : (Fin m → K) → Square K m := Matrix.diagonal
  let t : (Fin m × Fin m) × K → Square K m :=
    fun u => transvection u.1.1 u.1.2 u.2
  have cover : Units.val '' codes K m ⊆ Set.range d ∪ Set.range t := by
    rintro _ ⟨g,⟨x,hx⟩|⟨q,hq⟩,rfl⟩
    · exact Or.inl ⟨x,hx.symm⟩
    exact Or.inr ⟨((q.i,q.j),q.c),hq.symm⟩
  rw [generators,Set.ncard_image_of_injective _ (transport K m).injective,
    ← Set.ncard_image_of_injective (codes K m) Units.val_injective]
  refine (Set.ncard_le_ncard cover).trans ((Set.ncard_union_le _ _).trans ?_)
  simpa only [Nat.card_prod,Nat.card_fin,Nat.card_fun] using
    Nat.add_le_add (range_size d) (range_size t)

end QIso.StarBlocks.Linear
