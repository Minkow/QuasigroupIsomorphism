import Quasigroup.KernelOrbitSum

/-! Dichotomy for every abelian normal subgroup. In an unsplit
faithful action it is cyclic of order bounded by the cycle identity. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble.Linear
open Cross Tensor
universe u v w z
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    {I : Type w} {H : Subgroup G} {ρ : Rep G M} {N : ℕ}

local notation "End" => AddMonoid.End
variable {D : Subring (End M)} {U V : AddSubgroup M} {f : End M}

def ring (ρ : Rep G M) (H : Subgroup G) := Subring.closure (act ρ '' (H : Set G))

theorem generator {g : G} (m : g ∈ H) : act ρ g ∈ ring ρ H :=
  Subring.subset_closure ⟨g,m,rfl⟩

theorem commute_ring (h : ∀ g ∈ H, Commute (act ρ g) f) : Central (ring ρ H) f := by
  intro x hx
  induction hx using Subring.closure_induction with
  | mem x m =>
    obtain ⟨g,a,rfl⟩ := m
    exact h g a
  | zero => exact Commute.zero_left _
  | one => exact Commute.one_left _
  | add _ _ _ _ l r => exact l.add_left r
  | neg _ _ i => exact i.neg_left
  | mul _ _ _ _ l r => exact l.mul_left r

theorem all_commute (f : End M) (h : Intertwines ρ f) : Central (ring ρ H) f :=
  commute_ring fun g _ => h g

theorem abelian (ρ : Rep G M) (ab : ∀ x y : H, x*y = y*x) : Commutative (ring ρ H) := by
  intro f m
  apply commute_ring
  intro g h
  apply Commute.symm
  refine commute_ring (ρ := ρ) (H := H) ?_ f m
  intro x hx
  exact (show Commute x g from congrArg Subtype.val (ab ⟨x,hx⟩ ⟨g,h⟩)).map _

theorem normalized (ρ : Rep G M) (H : Subgroup G) [H.Normal] :
    Normalizes ρ (ring ρ H) := by
  intro g f m
  induction m using Subring.closure_induction with
  | mem x h =>
    obtain ⟨t,a,rfl⟩ := h
    rw [on_element]
    exact generator ((inferInstance : H.Normal).conj_mem t a g)
  | zero => rw [map_zero]; exact (ring ρ H).zero_mem
  | one =>
    rw [conjugate,mul_one,←map_mul,mul_inv_cancel,map_one]
    exact (ring ρ H).one_mem
  | add _ _ _ _ l r => rw [map_add]; exact (ring ρ H).add_mem l r
  | neg _ _ i => rw [map_neg]; exact (ring ρ H).neg_mem i
  | mul x y _ _ l r =>
    have w := (ring ρ H).mul_mem l r
    rw [conjugate,conjugate,←mul_assoc,←mul_assoc,mul_assoc _ (act ρ g⁻¹),
      ←map_mul,inv_mul_cancel,map_one,mul_one] at w
    rw [conjugate,←mul_assoc]
    exact w

variable [Finite M]

theorem free_of_unsplit [H.Normal] (ab : ∀ x y : H, x*y = y*x)
    (faith : Function.Injective ρ) (none : ¬Breaks ρ) : FreeOn ρ H := by
  intro g hg ne v eq
  by_contra nz
  have nonzero : act ρ g - 1 ≠ 0 := by
    intro h
    have k := (act_iff ρ g).mp (sub_eq_zero.mp h)
    exact ne (faith ((MonoidHom.mem_ker.mp k).trans (map_one ρ).symm))
  apply none
  exact of_kernel _ ((ring ρ H).sub_mem (generator hg) (ring ρ H).one_mem) nonzero
    v nz (sub_eq_zero.mpr eq) (abelian ρ ab) (normalized ρ H) all_commute

end QIso.Soluble.Linear
