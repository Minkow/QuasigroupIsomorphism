import Quasigroup.VectorChainNumbers

/-! Derive the prime set from the initial kernel term. The bound m is for the original base action. The positions of the current board can be different. -/
set_option autoImplicit false
namespace QIso.VectorChain
open Short Shifts FlagScan Separation VectorModel
universe u v
variable {G : Type u} [Group G] {H N : Subgroup G} {S : List G}
    {P : Finset ℕ} {d : ℕ} (cap : Cap P d)
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 140000
open Subgroup Schreier NormalSection
variable {b : ℕ} {R : List (List G)} [H.Normal] (v : KernelScan.Valid H b R)
    (power : ∀ g ∈ H, g^common P d = 1)
variable [Finite G] {Y : Type v} [MulAction G Y] [DecidableEq Y] [Finite Y]
    {U : List Y} {m : ℕ} (sz : Nat.card Y ≤ m) (base : Sims.Base (⊤ : Subgroup G) U)
    (gen : groupOf S = ⊤) (pos : 0 < m)
set_option synthInstance.maxSize 8192

def spectrum (U : List Y) (m : ℕ) (R : List (List G)) :=
  OrbitNumbers.support U m (KernelScan.term R 0)

omit [H.Normal] [Finite G] in
include v sz base in
theorem spectrum_eq : spectrum U m R = (Nat.card H).primeFactors :=
  OrbitNumbers.exact sz base (v.groups 0)

omit [H.Normal] [Finite G] in
include sz base pos in
theorem legal (R : List (List G)) : Cap (spectrum U m R) m :=
  OrbitNumbers.cap sz base _ pos

omit [H.Normal] in
include v sz base in
theorem kills : ∀ g ∈ H, g^common (spectrum U m R) m = 1 :=
  base_power base sz (spectrum_eq v sz base).ge

def scheme (A : Stage G) :
    Frame A H ((spectrum U m R).card*m) R.length :=
  compile (legal sz base pos R) v (kills v sz base) (Sims.decides sz base)
    (enough v sz base gen) gen (sectionSize_eq v sz base) A

omit [H.Normal] in
include sz base in
theorem spectrum_le (R : List (List G)) :
    (spectrum U m R).card ≤ (Nat.card G).primeFactors.card :=
  Finset.card_le_card (OrbitNumbers.below_group sz base _)

omit [H.Normal] in
include v sz base pos in
theorem total :
    (∑ i ∈ Finset.range R.length,
      ∑ k, (digits (legal sz base pos R) (sectionSize U m R i)).e k) ≤
      Nat.log 2 (Nat.card H) :=
  LayerModuli.total (legal sz base pos R) (sectionSize_eq v sz base) R.length

omit [H.Normal] in
include v sz base pos in
theorem partial_sum (t : ℕ) :
    2 ^ (∑ i ∈ Finset.range t, LayerModuli.bill (spectrum U m R) m (sectionSize U m R i)) *
      Nat.card (derived H t) ≤ Nat.card H :=
  LayerModuli.combined (legal sz base pos R) (sectionSize_eq v sz base) t

end QIso.VectorChain

