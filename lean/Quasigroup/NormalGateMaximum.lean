import Quasigroup.NormalGateWitness
import Quasigroup.SolubleCut

/-! There is a unique largest normal restriction with soluble intersection. Its index is at most the index furnished by the socle argument, and its membership test is independent of the choice of quotient. -/
set_option autoImplicit false
namespace QIso.NormalGate
open Short Separation Subgroup
universe u v w
variable {G : Type u} [Group G] {S T U : List G} {b : ℕ}
    {N A : Subgroup G}
set_option maxHeartbeats 950000

open Factors

theorem maximum [N.Normal] {L : Subgroup G} [L.Normal]
    (all : ∀ M : Subgroup N, M.Normal → IsSolvable M → M ≤ L.subgroupOf N)
    (B : Subgroup G) [B.Normal] (small : IsSolvable (N ⊓ B : Subgroup G)) :
    B ≤ gate N (N ⊓ L) := by
  have sub := caught all (N ⊓ B) inf_le_left small
  intro g m
  rw [mem]
  intro x h
  exact sub ((mem g).mp (contained N B m) x h)

structure Restriction (N J : Subgroup G) : Prop where
  normal : J.Normal
  soluble : IsSolvable (N ⊓ J : Subgroup G)
  greatest : ∀ B : Subgroup G, B.Normal → IsSolvable (N ⊓ B : Subgroup G) → B ≤ J
  test : ∀ T : List G, groupOf T = N → ∀ g, g ∈ J ↔ IsSolvable (obstruction T g)

theorem Restriction.unique {J L : Subgroup G} (a : Restriction N J) (b : Restriction N L) :
    J = L := le_antisymm (b.greatest _ a.normal a.soluble) (a.greatest _ b.normal b.soluble)

variable [Finite G]

theorem restriction (two : PairGeneration.{u}) (N : Subgroup G) [N.Normal] :
    ∃ J : Subgroup G, Restriction N J ∧
      Real.logb 2 J.index ≤ xi N * (2 + Real.logb 2 (2 + xi N)) := by
  obtain ⟨L,n,s,a,t⟩ := soluble_cut two N
  let J := gate N (N ⊓ L)
  refine ⟨J,⟨normal _ _,kernel s,fun B m r => maximum a B r,
      fun _ span => detected s a span⟩,le_trans ?_ t⟩
  have le : J.index ≤ L.index :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
      (Subgroup.index_dvd_of_le (contained N L))
  exact Real.logb_le_logb_of_le (by norm_num)
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)) (Nat.cast_le.mpr le)

end QIso.NormalGate

