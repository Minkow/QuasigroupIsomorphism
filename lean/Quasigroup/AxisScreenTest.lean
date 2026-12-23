import Quasigroup.AxisScreenSlot

/-! A successful conjugate needs only the representation on one name. The three lifts in H can be chosen independently. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisScreen
open Glue Glue.Active Gluing Finset Module
universe u
variable {I J H G : Type u} [Group H] [Group G] {π : H →* G}
    {p : ℕ} [Fact p.Prime] {E : I → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module (ZMod p) (E i)] {N : Kernel E π} {strip : J → Finset I}
    {L : Rows (ZMod p) E strip} (U : Laws N L) (S : Slots N p)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000

open Laws

variable [DecidableEq I] [DecidableEq J] (d₀ : ℕ) {d a h : ℕ}

open Planes.PlanarSL

theorem local_test (i : I) [Finite (E i)] (low : Nat.card (E i) ≤ 2^a)
    {t : Fin 3 → U.answer S d₀} (pass : Pass t (site U S d₀ i) p a)
    (x : Fin 3 → H) (e : ∀ j, π (x j) = (t j).val) :
    S.test (x 0) (x 1) (x 2) i := by
  obtain ⟨w,proj,screen⟩ := pass
  have pe : ∀ j, π (x j) = ((U.answer S d₀).subtype.comp (site U S d₀ i).subtype) (w j) :=
    fun j => (e j).trans (congrArg Subtype.val (proj j).symm)
  apply (stays U S d₀ i).triple_test (T := w) (pe 0) (pe 1) (pe 2)
  rw [product_word]
  have order : Nat.card (E i) = p^finrank (ZMod p) (E i) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod]
  exact screen order low _

theorem conjugated (i : I) [Finite (E i)] (low : Nat.card (E i) ≤ 2^a)
    (t : Fin 3 → U.answer S d₀) (g : U.answer S d₀)
    (pass : Pass (turn t g) (site U S d₀ i) p a) :
    let c := U.choose S d₀ g
    let v := fun j => c * U.choose S d₀ (t j) * c⁻¹
    S.test (v 0) (v 1) (v 2) i := by
  refine local_test U S d₀ i low pass (fun j =>
    U.choose S d₀ g * U.choose S d₀ (t j) * (U.choose S d₀ g)⁻¹) ?_
  intro j
  rw [map_mul,map_mul,map_inv,U.chosen,U.chosen]; rfl

end QIso.AxisScreen

