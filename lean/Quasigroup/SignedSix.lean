import Quasigroup.SignedIndexOmitted

/-! Choose six pivot indices and bound the index of the retained region. -/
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

def remaining (P : Fin 6 ↪ I) : Set I := (Set.range P)ᶜ

def chooseSix (h : 6 ≤ Fintype.card I) : Fin 6 ↪ I :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin]))

variable (P : Fin 6 ↪ I)

omit [DecidableEq I] [Fintype I] in
theorem apart : Outside P (remaining P) := fun _ m r e => m ⟨r,e.symm⟩

omit [DecidableEq I] in
theorem size_remaining : 6 + (remaining P).ncard = Fintype.card I := by
  have h := Set.ncard_add_ncard_compl (Set.range P)
  rw [Set.ncard_range_of_injective P.injective,Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card,Fintype.card_fin] at h
  exact h

omit [DecidableEq I] in
theorem space (h : 9 ≤ Fintype.card I) : 2 < (remaining P).ncard := by
  have a := size_remaining P
  omega

omit [DecidableEq I] in
theorem retains (h : 7 ≤ Fintype.card I) : (remaining P).Nonempty := by
  have a := size_remaining P
  exact (Set.ncard_pos (Set.toFinite _)).mp (by omega)

theorem six_index [Finite K] (h : HasRoots F form Set.univ) (room : 7 ≤ Fintype.card I) :
    (F.region form (remaining P)).relIndex (F.region form Set.univ) ≤
      Nat.card (V I K)^14 := by
  obtain ⟨j,m⟩ := retains P room
  have t := h.region_index (Set.subset_univ _) m P (by
    intro i _ a
    exact not_not.mp a)
  rwa [Nat.card_fin,←pow_mul] at t

end QIso.Signed
