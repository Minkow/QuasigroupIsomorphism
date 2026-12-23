import Quasigroup.CrossRowPair

/-! Any nonidentity special linear block with one spare
coordinate normally generates the whole group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cross
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {A B H R : Subgroup G}

local notation "End" => AddMonoid.End
variable {M : Type v} [AddCommGroup M] {x y : G} {U : AddSubgroup M}

variable {p l a b : ℕ}

open Matrix BlockTest
variable {N : Type w} [Fintype N] [DecidableEq N] {K : Type*} [Field K]
    {i j k t : N}

local notation "SL" => SpecialLinearGroup N K
variable {o v r : N} {S T : Set N} {g h : SpecialLinearGroup N K}

theorem Inside.mul (d : Inside S g) (e : Inside S h) : Inside S (g*h) := by
  have eq : off (g*h) = off g + off h + off g * off h := by
    rw [off,SpecialLinearGroup.coe_mul,off_add g,off_add h,
      Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one]
    abel
  intro a b nz
  rw [eq,Matrix.add_apply,Matrix.add_apply,Matrix.mul_apply] at nz
  constructor
  · by_contra u
    simp only [d.avoid_row u,e.avoid_row u,zero_mul,Finset.sum_const_zero,
      add_zero,ne_eq,not_true_eq_false] at nz
  by_contra u
  simp only [d.avoid_col u,e.avoid_col u,mul_zero,Finset.sum_const_zero,
    add_zero,ne_eq,not_true_eq_false] at nz

theorem Inside.normal (d : Inside S g) (ne : g ≠ 1) (m : o ∉ S)
    {H : Subgroup (SpecialLinearGroup N K)} [H.Normal] (u : g ∈ H) : H = ⊤ := by
  obtain ⟨i,j,k⟩ := off_element g⁻¹ (inv_ne_one.mpr ne)
  obtain ⟨x,y⟩ := d.inv i j k
  obtain ⟨v,z,t⟩ := d.second ne j
  have f : o ≠ i := fun q => m (q.symm ▸ x)
  have a : o ≠ j := fun q => m (q.symm ▸ y)
  have b : o ≠ v := fun q => m (q.symm ▸ z)
  have h := commutator_le_left H ⊤ (commutator_mem_commutator u (mem_top (move K f 1)))
  have e := commutator_le_left H ⊤ (commutator_mem_commutator h
    (mem_top (move K t.symm (off g⁻¹ i j)⁻¹)))
  rw [read_single f t.symm b d m k] at e
  exact normal_move b a t.symm e

end QIso.Cross
