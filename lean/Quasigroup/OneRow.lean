import Quasigroup.RowIdeals

/-! Find the first increase for a single new module generator.
A difference of lifts with the same last allowed row uses one
fewer row. Its image is already in the old submodule. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing.Rows
open MulOpposite
universe u v w t
variable {R : Type u} [Ring R] {F : Type v} [Field F] {m : ℕ}
    (ρ : R →+* Matrix (Fin m) (Fin m) F)
    {M : Type w} [AddCommGroup M] [Module Rᵐᵒᵖ M]

variable (N : Submodule Rᵐᵒᵖ M) (x : M)

def grows (k : ℕ) := ∃ r ∈ firstRows ρ k, r • x ∉ N

theorem first_increase (faithful : Function.Injective ρ) (outside : x ∉ N) :
    ∃ i : Fin m, grows ρ N x (i.val+1) ∧ ¬grows ρ N x i.val := by
  have h : ∃ k, grows ρ N x k := ⟨m,1,last _ _,by rw [one_smul]; exact outside⟩
  have low : ¬ grows ρ N x 0 := by
    rintro ⟨r,hr,ne⟩
    exact ne (by rw [empty ρ faithful hr,zero_smul]; exact N.zero_mem)
  have t := Nat.find_spec h
  have hi := Nat.find_min' h (show grows ρ N x m from ⟨1,last _ _,by
    rw [one_smul]; exact outside⟩)
  have ne : Nat.find h ≠ 0 := fun e => low (e ▸ t)
  refine ⟨⟨Nat.find h - 1,by omega⟩,?_,Nat.find_min h (by dsimp; omega)⟩
  simpa only [Nat.sub_add_cancel (Nat.pos_of_ne_zero ne)] using t

theorem larger {k : ℕ} (h : grows ρ N x k) : N < addRows ρ N x k := by
  obtain ⟨r,hr,ne⟩ := h
  exact lt_of_le_not_ge (old _ _ _ _) fun le => ne
    (le ((express _).mpr ⟨r,hr,by rw [sub_self]; exact N.zero_mem⟩))

variable [Finite F]

theorem bound (i : Fin m) (same : ¬grows ρ N x i.val) :
    Bound N.toAddSubgroup (addRows ρ N x (i.val+1)).toAddSubgroup (Nat.card F ^ m) := by
  let E := addRows ρ N x (i.val+1)
  let r (y : M) := if h : y ∈ E then ((express ρ).mp h).choose else 0
  have rep (y : M) (hy : y ∈ E) :
      r y ∈ firstRows ρ (i.val+1) ∧ y - r y • x ∈ N := by
    rw [show r y = ((express ρ).mp hy).choose from dif_pos hy]
    exact ((express ρ).mp hy).choose_spec
  refine encode (fun y => ρ (r y).unop i) (by rw [Nat.card_fun,Nat.card_fin]) ?_
  intro y hy z hz eq
  obtain ⟨a,b⟩ := rep y hy
  obtain ⟨c,d⟩ := rep z hz
  have diff : (r y-r z) • x ∈ N := by
    by_contra ne
    exact same ⟨_,one_less ρ i a c eq,ne⟩
  rw [sub_smul] at diff
  have id : y-z = (y-r y • x) - (z-r z • x) + (r y • x-r z • x) := by abel
  rw [id]
  exact N.add_mem (N.sub_mem b d) diff

end QIso.Gluing.Rows
