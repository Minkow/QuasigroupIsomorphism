import Quasigroup.SpecialFrames

/-! Enlarge the selected block while fixing every support datum.
The lost dimension is at most dim A plus codim B. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Frame
open Module LinearMap
universe u v w t
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {F : Type w} [AddCommGroup F] [Module k F] {A B : Submodule k V}

variable {a : Pair k F V}

theorem Valid.splits (h : Valid a) : IsCompl (LinearMap.range a.1) (ker a.2) := by
  constructor
  · apply Submodule.disjoint_def.mpr
    rintro _ ⟨x,rfl⟩ hx
    have e := mem_ker.mp hx
    rw [h.eval] at e
    rw [e,map_zero]
  apply codisjoint_iff_le_sup.mpr
  intro x _
  exact Submodule.mem_sup.mpr ⟨_,⟨a.2 x,rfl⟩,_,(h.project x).property,
    show a.1 (a.2 x) + (x - a.1 (a.2 x)) = x by abel⟩

theorem discard (A D : Submodule k V) :
    ∃ C : Submodule k V, C ≤ D ∧ Disjoint C A ∧ (A ⊓ D) ⊔ C = D := by
  obtain ⟨C,h,e⟩ := IsModularLattice.exists_disjoint_and_sup_eq (inf_le_right (a := A) (b := D))
  have le : C ≤ D := le_sup_right.trans e.le
  refine ⟨C,le,Submodule.disjoint_def.mpr ?_,e⟩
  exact fun x hx ha => Submodule.disjoint_def.mp h x ⟨ha,le hx⟩ hx

structure Large (A B : Submodule k V) (a : Pair k F V) (U W : Submodule k V) : Prop where
  pair : IsCompl U W
  containing : LinearMap.range a.1 ≤ U
  inside : U ≤ B
  fixed : A ≤ W
  idle : W ≤ ker a.2
  loss : finrank k W ≤ finrank k A + finrank k (V ⧸ B)

variable [FiniteDimensional k V] [FiniteDimensional k F]

theorem Good.enlarge (h : Good A B a) : ∃ U W, Large A B a U W := by
  let D := B ⊓ ker a.2
  obtain ⟨C,cd,ca,span⟩ := discard A D
  have ck : C ≤ ker a.2 := cd.trans inf_le_right
  have ak : A ≤ ker a.2 := fun _ hx => mem_ker.mpr (h.kills _ hx)
  obtain ⟨Z,z,ez⟩ := IsModularLattice.exists_disjoint_and_sup_eq (sup_le ck ak)
  let W := A ⊔ Z
  have cw : Disjoint C W := ca.disjoint_sup_right_of_disjoint_sup_left z
  have kw : C ⊔ W = ker a.2 := (sup_assoc C A Z).symm.trans ez
  have pair : IsCompl (LinearMap.range a.1 ⊔ C) W :=
    cw.isCompl_sup_left_of_isCompl_sup_right (by rw [kw]; exact h.left.splits)
  refine ⟨_,_,pair,le_sup_left,sup_le ?_ (cd.trans inf_le_left),le_sup_left,
    le_sup_right.trans kw.le,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact h.into x
  have sum := Submodule.finrank_sup_add_finrank_inf_eq (A ⊓ D) C
  rw [span] at sum
  have le := Submodule.finrank_mono (inf_le_left (a := A) (b := D))
  have bd : finrank k B ≤ finrank k D + finrank k F := row_rank a B
  have f := Submodule.finrank_add_eq_of_isCompl pair
  have u := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range a.1) C
  rw [disjoint_iff.mp (h.left.splits.disjoint.mono_right ck),
    finrank_range_of_inj (injective_of_comp_eq_id _ _ h.left)] at u
  simp only [finrank_bot,add_zero] at u
  have d := B.finrank_quotient_add_finrank
  omega

end QIso.Glue.Frame
