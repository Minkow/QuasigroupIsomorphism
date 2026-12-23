import Quasigroup.SignedColumn

/-! Produce a unit pivot without a field-scalar operation. A single
spare index suffices when the only nonzero entry already lies at the pivot. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}
local notation "End" => AddMonoid.End

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]

open Moving
variable {g r : G} {H D : Subgroup G}

variable {F : Component s I G} {C J B : Set I} {form : Bool}

variable {z v w : V I K}

theorem State.nonzero (F : Component s I G) (t : State s form J g)
    (hi : i ∈ J) (d : Side) :
    ∃ e k, k ∈ J ∧ row e k (col K g d i) ≠ 0 ∧ (e = d ∨ form = true) := by
  by_contra! bad
  have z : col K g d i = 0 := by
    apply rows
    intro e k
    rw [map_zero]
    by_cases m : k ∈ J
    · by_contra ne
      obtain ⟨a,b⟩ := bad e k m ne
      have eq : e = opp d := by cases e <;> cases d <;> first | rfl | exact (a rfl).elim
      rw [eq] at ne
      exact ne (t.linear_row (Bool.eq_false_of_not_eq_true b) _ _ _)
    exact t.remote_row F hi m _ _
  have v : atom d i (1:K) = 0 := MulAction.injective g (z.trans (smul_zero g).symm)
  have q := row_self d i (1:K)
  rw [v,map_zero] at q
  exact zero_ne_one q

namespace HasRoots
variable (h : HasRoots F form J) (hi : i ∈ J) (hj : j ∈ J) (ne : i ≠ j)
include h

theorem make_one (m : i ∈ J) (n : k ∈ J) (ik : i ≠ k) (z : V I K) (a : row d k z ≠ 0) :
    ∃ u ∈ F.region form J, row d i (u • z) = 1 := by
  obtain ⟨u,b,c⟩ := h.move d m n ik (Set.Subset.refl J)
    ((1 - row d i z) / row d k z)
  refine ⟨u,b,?_⟩
  change row d i (acts (V I K) u z) = _
  rw [c,step_hit,div_mul_cancel₀ _ a]
  abel

include hi hj ne
theorem main_row (hk : k ∈ J) (z : V I K) (a : row d k z ≠ 0) :
    ∃ u ∈ F.region form J, row d i (u • z) = 1 := by
  rcases eq_or_ne i k with rfl|ik
  · obtain ⟨u,b,c⟩ := h.make_one hj hi ne.symm z a
    obtain ⟨v,q,l⟩ := h.make_one hi hj ne (u • z) (d := d) (by rw [c]; exact one_ne_zero)
    exact ⟨v*u,(F.region _ _).mul_mem q b,by rw [mul_smul,l]⟩
  exact h.make_one hi hk ik z a

theorem start (t : State s form J g) (d : Side) :
    ∃ u ∈ F.region form J, row d i (col K (u*g) d i) = 1 := by
  obtain ⟨e,k,hk,x,m⟩ := t.nonzero F hi d
  rcases eq_or_ne e d with rfl|ed
  · obtain ⟨u,b,c⟩ := h.main_row hi hj ne hk _ x
    exact ⟨u,b,by rw [col_mul,c]⟩
  have a : e = opp d := by cases e <;> cases d <;> first | rfl | exact (ed rfl).elim
  rw [a] at x
  have spare : ∃ l ∈ J, l ≠ k := by
    rcases eq_or_ne i k with rfl|ik
    · exact ⟨j,hj,ne.symm⟩
    exact ⟨i,hi,ik⟩
  obtain ⟨l,hl,lk⟩ := spare
  let z := col K g d i
  obtain ⟨u,b,c⟩ := h.paired (m.resolve_left ed) d hl hk lk
    ((1 - row d l z) / row (opp d) k z)
  have y : row d l (u • z) = 1 := by
    change row d l (acts (V I K) u z) = _
    rw [c,pair_hit _ _ lk,div_mul_cancel₀ _ x]
    abel
  obtain ⟨v,q,n⟩ := h.main_row hi hj ne hl (u • z) (d := d) (by rw [y]; exact one_ne_zero)
  exact ⟨v*u,(F.region _ _).mul_mem q b,by rw [col_mul,mul_smul]; exact n⟩

end HasRoots

end QIso.Signed
