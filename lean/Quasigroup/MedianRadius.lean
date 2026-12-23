import Quasigroup.MedianGreatest

/-! Every subgroup with score at most that of the reference lies within twice its radius on the logarithmic scale. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Median
open Finset
universe u v w t s i j
variable {G : Type u} [AddCommGroup G] [Finite G] {I : Type v}
  {F : Finset I} {S : I → AddSubgroup G} {U V : AddSubgroup G}

theorem via_all (F : Finset I) (S : I → AddSubgroup G) (U V : AddSubgroup G) :
    gap U V ^ F.card ≤ score F S U * score F S V := by
  unfold score
  rw [← prod_mul_distrib,← prod_const]
  exact prod_le_prod' fun i _ => (triangle U (S i) V).trans_eq (by rw [symmetry (S i) V])

theorem radius {K : ℕ} (h : F.Nonempty) (near : ∀ i ∈ F, gap V (S i) ≤ K)
    (value : score F S U ≤ score F S V) : gap U V ≤ K^2 := by
  have upper : score F S V ≤ K^F.card := by
    rw [← prod_const]
    exact prod_le_prod' near
  have a : gap U V^F.card ≤ (K^2)^F.card :=
    (via_all F S U V).trans ((Nat.mul_le_mul (value.trans upper) upper).trans_eq (by
      rw [← sq,← pow_mul,← pow_mul,mul_comm]))
  by_contra! e
  exact a.not_gt (Nat.pow_lt_pow_left e (card_pos.mpr h).ne')

theorem close {K : ℕ} (h : F.Nonempty) (near : ∀ i ∈ F, gap V (S i) ≤ K)
    (best : Best F S U) : gap U V ≤ K^2 :=
  radius h near (best _)

def Within (D : Finset (AddSubgroup G)) (V : AddSubgroup G) (k : ℕ) :=
  ∀ U, gap U V ≤ k → U ∈ D

def Wins (F : Finset I) (S : I → AddSubgroup G) (D : Finset (AddSubgroup G)) (U : AddSubgroup G) :=
  U ∈ D ∧ ∀ W ∈ D, score F S U ≤ score F S W ∧
    (score F S U = score F S W → Nat.card W ≤ Nat.card U)

theorem local_wins {K : ℕ} (h : F.Nonempty) (near : ∀ i ∈ F, gap V (S i) ≤ K)
    {D : Finset (AddSubgroup G)} (all : Within D V (K^2)) :
    Wins F S D U ↔ U = center F S := by
  have g := canonical F S
  have w := all _ (close h near g.1)
  constructor
  · intro u
    obtain ⟨eq,ord⟩ := u.2 _ w
    have e := le_antisymm eq (g.1 _)
    have t : Best F S U := fun L => e.trans_le (g.1 L)
    exact AddSubgroup.eq_of_le_of_card_ge (g.2 _ t) (ord e)
  rintro rfl
  refine ⟨w,fun W _ => ⟨g.1 W,fun e => ?_⟩⟩
  exact AddSubgroup.card_le_of_le (g.2 _ fun L => e.symm.trans_le (g.1 L))

end QIso.Median

