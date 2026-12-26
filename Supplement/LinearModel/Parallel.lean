import Supplement.LinearModel.SplitBound
import Supplement.LinearModel.Binary
import Supplement.Toric.Common

/-!
# Parallel matrix units have zero mixed displacement

Use the split torus for every field of order greater than two. Over
the binary field, use floor(n/2) independent cubic blocks. These bounds
only require an action on an elementary abelian group, even before the
irreducibility and density hypotheses are applied.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LinearModel
open Matrix Subgroup BlockTest Steinberg Commuting
universe u v w
variable {K : Type u} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {V : Type v} [AddCommGroup V] {G : Type w} [Group G] {i j k l : N}
variable {R : SpecialLinearGroup N K →* Ops V} {x y : SpecialLinearGroup N K}

theorem binary_cubes [CharP K 2] (m : MovingPairs R) (room : 7 ≤ Fintype.card N) :
    ∃ a x : Fin (Fintype.card N / 2) → SpecialLinearGroup N K, Toric.Cubes R a x := by
  let I := Fin (Fintype.card N / 2)
  obtain ⟨e⟩ : Nonempty ((I × Bool) ↪ N) := Function.Embedding.nonempty_of_card_le
    (by unfold I; rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]; omega)
  have ne (i : I) : e (i,true) ≠ e (i,false) := e.injective.ne (by simp)
  have off (i j : I) (ij : i ≠ j) (s t : Bool) : e (i,s) ≠ e (j,t) :=
    e.injective.ne (fun a => ij (congrArg Prod.fst a))
  have a (i j : I) : Commute (cycle K (ne i)) (cycle K (ne j)) := by
    by_cases d : i = j
    · subst j; exact Commute.refl _
    exact together K _ _ (off _ _ d _ _) (off _ _ d _ _) (off _ _ d _ _) (off _ _ d _ _)
  exact ⟨(fun i => cycle K (ne i)),(fun i => move K (ne i) 1),
    (fun i => cube K (by omega) _),a,(fun i => invert K _),
    (fun i j d => skip _ _ (off _ _ d _ _) (off _ _ d _ _) 1 (off _ _ d _ _) (off _ _ d _ _)),
    (fun i j d => parallel _ _ (off _ _ d _ _) (off _ _ d _ _) 1 1),
    (fun i j d => cycles_move room m _ _ (off _ _ d _ _) (off _ _ d _ _)
      (off _ _ d _ _) (off _ _ d _ _))⟩

theorem binary_bound [CharP K 2] [Finite V] [CharP (Ops V) 2]
    (m : MovingPairs R) (room : 7 ≤ Fintype.card N) :
    2 ^ ((Fintype.card N / 2).choose 2) ≤ Nat.card V := by
  obtain ⟨a,x,c⟩ := binary_cubes m room
  simpa only [Fintype.card_fin] using cubic R a x c.per c.comm c.inv c.other c.both c.m

theorem binary_characteristic (K : Type u) [Field K] [Finite K] (p : ℕ) [Fact p.Prime]
    [CharP K p] (q : Nat.card K = 2) : p = 2 := by
  letI := Fintype.ofFinite K
  apply (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp
  rw [←q,Nat.card_eq_fintype_card]
  exact (CharP.cast_eq_zero_iff K p _).mp (FiniteField.cast_card_eq_zero K)

variable [Finite K] [Finite V] (p : ℕ) [Fact p.Prime] [CharP (Ops V) p]
include p

theorem vanish (h : 5 ≤ Fintype.card N) (proper : R.ker ≠ ⊤)
    (hd : 2 ^ 36 ≤ Nat.card V)
    (big : Nat.card V ^ 19 < Nat.card K ^ (Fintype.card N ^ 2)) :
    11 ≤ Fintype.card N ∧ ParallelZero R := by
  letI := defining p h proper big
  have room := large h hd big (torus p h proper)
  refine ⟨room,?_⟩
  by_contra bad
  have h' : 7 ≤ Fintype.card N := by omega
  have m := moving h' bad
  by_cases hi : 3 ≤ Nat.card K
  · exact no_record room hi big (split_bound p m h' hi)
  have q : Nat.card K = 2 := by have := Finite.one_lt_card (α := K); omega
  have t := binary_characteristic K p q
  subst p
  have b := ceiling hd big (a := 1) (by rw [q,pow_one])
  have l : 27 ≤ Fintype.card N := by nlinarith
  rw [q] at big
  have x := Nat.pow_le_pow_left (binary_bound m h') 19
  rw [←pow_mul] at x
  exact big.not_ge ((Nat.pow_le_pow_right (by decide) (binary_margin l)).trans x)

end QIso.Supplement.LinearModel
