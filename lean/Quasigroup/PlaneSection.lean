import Quasigroup.PlaneSplit
import Quasigroup.LocalClass

/-! Use the real additive lower central quotients. Equality of two
plane actions on a class implies that their relative rotation fixes it. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Weighted
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {x y z : G}

variable {H : Subgroup G} [H.Normal] {i j k n s : ℕ}

variable {p r : ℕ}

open Corners
variable {I : Type w} [Fintype I] {g : I → G}

local notation "End" => AddMonoid.End
variable {t : Index s n}

theorem slot_order (H : Subgroup G) [H.Normal] (t : Index s n) :
    Nat.card (Slot H t) = Nat.card (piece H t.val) :=
  Nat.card_congr Additive.toMul

theorem slot_power [Finite G] (prime : p.Prime) (pg : IsPGroup p H) (t : Index s n) :
    ∃ d, Nat.card (Slot H t) = p^d := by
  haveI : Fact p.Prime := ⟨prime⟩
  obtain ⟨w,h⟩ := IsPGroup.iff_card.mp pg
  have le : level H t.val ≤ H := decrease H (show 1 ≤ t.val from (valid t).pos)
  have d : Nat.card (piece H t.val) ∣ p^w :=
    (show Nat.card (piece H t.val) ∣ Nat.card (level H t.val) from
      ⟨_,order H t.val⟩).trans ((card_dvd_of_le le).trans (dvd_of_eq h))
  obtain ⟨k,_,e⟩ := (Nat.dvd_prime_pow prime).mp d
  exact ⟨k,(slot_order _ _).trans e⟩

def onSlot (H : Subgroup G) [H.Normal] (t : Index s n) (g : G) : End (Slot H t) :=
  MonoidHom.toAdditive (QuotientGroup.map (den H t.val) (den H t.val)
    (MulAut.conjNormal g : MulAut (level H t.val)).toMonoidHom
    (fun x m => (inferInstance : (level H (t.val+1)).Normal).conj_mem x.val m g))

theorem put_conj (g : G) (x : level H t.val) :
    onSlot H t g (put H t x) = put H t (MulAut.conjNormal g x) := rfl

theorem put_diff {x y : level H t.val} (e : put H t x = put H t y) :
    x.val/y.val ∈ level H (t.val+1) := by
  change (↑x : piece H t.val) = ↑y at e
  have k := QuotientGroup.eq_iff_div_mem.mp e
  exact k

theorem put_fixed (g : G) (x : level H t.val) :
    onSlot H t g (put H t x) = put H t x ↔ ⁅g,x.val⁆ ∈ level H (t.val+1) := by
  rw [put_conj]
  change (↑(MulAut.conjNormal g x) : piece H t.val) = ↑x ↔ _
  rw [QuotientGroup.eq_iff_div_mem,div_eq_mul_inv]
  rfl

omit [Fintype I] in
theorem split_fixed (i j : I)
    (h : ∀ x : Slot H t, ∃ y z, onSlot H t (g i) y = y ∧ onSlot H t (g j) z = z ∧ y+z = x) :
    level H t.val ≤ closure {x | x ∈ level H t.val ∧
      (⁅g i,x⁆ ∈ level H (t.val+1) ∨ ⁅g j,x⁆ ∈ level H (t.val+1))} := by
  intro x m
  obtain ⟨u,v,a,b,e⟩ := h (put H t ⟨x,m⟩)
  obtain ⟨y,rfl⟩ := onto H t u
  obtain ⟨z,rfl⟩ := onto H t v
  have k : x / (y.val*z.val) ∈ level H (t.val+1) := by
    rw [←put_mul] at e
    exact put_diff e.symm
  rw [←div_mul_cancel x (y.val*z.val)]
  refine Subgroup.mul_mem _ (subset_closure ⟨decrease H (Nat.le_succ _) k,.inl ?_⟩)
    (Subgroup.mul_mem _ (subset_closure ⟨y.property,.inl ((put_fixed _ _).mp a)⟩)
      (subset_closure ⟨z.property,.inr ((put_fixed _ _).mp b)⟩))
  exact commutator_le_right ⊤ _ (commutator_mem_commutator (mem_top _) k)

end QIso.Weighted
