import Quasigroup.EncodeParameters

/-! The bound on the entire parameter pool is independent of the
chosen component and all coordinate charts. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset Rank FSize Parameters
universe u v
variable {α : Type u} [Fintype α] {Ω : Type v} [DecidableEq Ω] [Fintype Ω]
    {P : Table α} {A : Finset Ω} {M k h C s z : ℕ} {G : OrbitData P Ω C M}
    {vy : VeblenYoung.{v}}

namespace Layout
variable (L : Layout G A s k h vy)

def ticket : Ticket (↥A) :=
  (L.U.start,L.U.B.toList.map L.embedding,pack (D := L.U.F) (vy := vy) (wide := by decide)
    L.embedding ⟨L.seeds,L.selected.origin⟩)

theorem included : L.ticket ∈ pool univ h C := by
  unfold ticket pool
  refine mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨entry ?_ (fun _ _ => mem_univ _),
    packed L.embedding _⟩⟩
  simp only [List.length_map,length_toList]
  exact (Nat.le_add_right _ _).trans L.U.budget

end Layout
namespace OrbitData
variable (G : OrbitData P Ω C M)

theorem onto : Function.Surjective G.index := by
  intro x
  obtain ⟨a,h⟩ := card_pos.mp (G.positive.trans_le (G.low x))
  exact ⟨a,(mem_filter.mp h).2⟩

include G in
theorem card : A.card ≤ Fintype.card α :=
  (card_le_univ A).trans (Fintype.card_le_of_surjective G.index G.onto)

end OrbitData
namespace ZScale

theorem ticket_length (hz : 0 < z) :
    Parameters.length (depth z) (ZScale.bound z) ≤ 4*10^15*z^3 := by
  have bh := base hz
  have kt := (slots hz).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right hz (by decide : 2 ≤ 3)))
  have e : 10*Rank.slots (bridge (depth z)) 64 ≤ K (depth z) :=
    (Nat.le_add_right _ _).trans (steps _)
  unfold B at bh
  unfold Parameters.length
  have := Nat.one_le_pow 3 z hz
  norm_num at *
  omega

include G in
theorem pool_bound {n : ℕ} (A : Finset Ω) (ready : Ready n z) (sub : Fintype.card α ≤ n) :
    (pool (univ : Finset ↥A) (depth z) (ZScale.bound z)).card ≤
      n^(8*10^15*z^3) := by
  have cap := (G.card (A := A)).trans sub
  have size : (univ : Finset ↥A).card + 1 ≤ n^2 := by
    rw [card_univ,Fintype.card_coe,sq]
    have := ready.lowerN
    have := Nat.mul_le_mul_left n ready.lowerN
    omega
  exact (Parameters.bound _ _ _).trans ((Nat.pow_le_pow_left size _).trans
    ((Nat.pow_le_pow_right (by have := ready.lowerN; positivity)
      (ticket_length ready.largeZ.pos)).trans_eq (by rw [← pow_mul]; ring)))

end ZScale
end QIso.Geometry
