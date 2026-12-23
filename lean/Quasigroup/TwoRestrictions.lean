import Quasigroup.LargeFrame

/-! Meet two requirements on the image and two on the subspace to
be killed. Enlarge the latter to a complement once, for both of
the directions that use this block. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SmallIndex
open LinearMap Module
universe u v w t r s
variable {K : Type u} [Field K] {A : Type v} [AddCommGroup A] [Module K A]
    {D : Type w} [AddCommGroup D] [Module K D]
    {B : Type t} [AddCommGroup B] [Module K B]

variable [FiniteDimensional K A]

theorem complement (B L : Submodule K A) :
    ∃ U W, IsCompl U W ∧ U ≤ B ∧ L ≤ W ∧
      finrank K W ≤ finrank K (A ⧸ B) + finrank K L := by
  obtain ⟨U,ub,ul,e⟩ := Glue.Frame.discard L B
  obtain ⟨Z,c⟩ := exists_isCompl (U ⊔ L)
  have co := ul.isCompl_sup_right_of_isCompl_sup_left c
  refine ⟨U,L ⊔ Z,co,ub,le_sup_left,?_⟩
  have a := Submodule.finrank_add_eq_of_isCompl co
  have b := (L ⊓ B).finrank_sup_add_finrank_inf_eq U
  rw [e] at b
  have d := Submodule.finrank_mono (inf_le_left : L ⊓ B ≤ L)
  have f := B.finrank_quotient_add_finrank
  omega

theorem two_restrictions (B C L M : Submodule K A) (r : ℕ)
    (b : finrank K A ≤ finrank K B + 2*r)
    (c : finrank K A ≤ finrank K C + 2*r)
    (l : finrank K L ≤ 2*r) (m : finrank K M ≤ 2*r) :
    ∃ U W, IsCompl U W ∧ U ≤ B ⊓ C ∧ L ⊔ M ≤ W ∧ finrank K W ≤ 8*r := by
  obtain ⟨U,W,h,x,y,z⟩ := complement (B ⊓ C) (L ⊔ M)
  refine ⟨U,W,h,x,y,z.trans ?_⟩
  have a := B.finrank_sup_add_finrank_inf_eq C
  have d := L.finrank_sup_add_finrank_inf_eq M
  have e := (B ⊔ C : Submodule K A).finrank_le
  have f := (B ⊓ C : Submodule K A).finrank_quotient_add_finrank
  omega

theorem others : ∀ i : Fin 3, ∃ j k : Fin 3, ∀ l : Fin 3, l ≠ i → l = j ∨ l = k := by decide

theorem third : ∀ i k : Fin 3, ∃ j : Fin 3, i ≠ j ∧ j ≠ k := by decide

end QIso.SmallIndex
