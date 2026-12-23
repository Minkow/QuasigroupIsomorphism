import Quasigroup.AxisScreenTest
import Quasigroup.RowBudget

/-! Convert a bound at every small-index subgroup to one family of conjugators. The slot condition is needed only for active names. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisScreen
open Glue Glue.Active Gluing Finset Module
universe u
variable {α : Type u} [Fintype α] {P : Table α} {V : Family P} {H G : Type u} [Group H] [Group G] {π : H →* G}
    {p : ℕ} [Fact p.Prime] {E : V.Names → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module (ZMod p) (E i)] {N : Kernel E π} {L : V.Equations 3 (ZMod p) E} (U : Laws N L) (S : Slots N p)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000

open Laws

variable [∀ i, Finite (E i)] (d₀ : ℕ) {d a h : ℕ}

theorem rate (small : Fintype.card α ≤ 2^d) (low : ∀ i ∈ V.active, Nat.card (E i) ≤ 2^a)
    {t : Fin 3 → U.answer S d₀} (c : Covered t p d a h) :
    ∃ (Y : Type u) (_ : Fintype Y) (_ : Nonempty Y) (x : Y → H),
      Family.rate S h x (U.choose S d₀ (t 0)) (U.choose S d₀ (t 1)) (U.choose S d₀ (t 2)) := by
  obtain ⟨Y,fy,ny,f,m⟩ := c
  letI := Fintype.ofFinite Y
  let x := U.choose S d₀ ∘ f
  refine ⟨Y,inferInstance,ny,x,?_⟩
  intro i hi
  have ne := m (site U S d₀ i) ((degree U S d₀ i).trans (V.index_count.trans small))
  let ok := fun y => Family.success S x (U.choose S d₀ (t 0)) (U.choose S d₀ (t 1))
      (U.choose S d₀ (t 2)) y i
  have f₀ : draws Y ok h := ne.mono fun y e =>
    conjugated U S d₀ i (low i hi) t (f y) e
  unfold draws at f₀
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype] at f₀
  exact f₀

end QIso.AxisScreen

