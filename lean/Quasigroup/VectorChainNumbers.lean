import Quasigroup.VectorChainWalk
import Quasigroup.OrbitNumbersSupport

/-! The table for the first stored term gives all necessary primes. A single order for the ambient group and the orders of the successive terms give the exact quotient indices used by the fallback. -/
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
    (gen : groupOf S = ⊤)

def volume (U : List Y) (m : ℕ) (S : List G) := (OrbitNumbers.read U m S).prod

omit [Finite G] in
include sz base in
theorem order_of (gen : groupOf S = N) : volume U m S = Nat.card N := by
  rw [volume,OrbitNumbers.order sz base,gen]

def fee (U : List Y) (m : ℕ) (R : List (List G)) (a i : ℕ) :=
  a / volume U m (KernelScan.term R i)

omit [H.Normal] in
include v sz base gen in
theorem fee_eq (i : ℕ) :
    fee U m R (volume U m S) i = (derived H i).index := by
  rw [fee,order_of sz base gen,Subgroup.card_top,order_of sz base (v.groups i),
    ←(derived H i).index_mul_card]
  exact Nat.mul_div_cancel _ Nat.card_pos

omit [H.Normal] in
include v sz base gen in
theorem enough (i : ℕ) : Small ⊤ (derived H i) (fee U m R (volume U m S) i) :=
  ReturnCap.index (fee_eq v sz base gen i).ge

def sectionSize (U : List Y) (m : ℕ) (R : List (List G)) (i : ℕ) :=
  volume U m (KernelScan.term R i) / volume U m (KernelScan.term R (i+1))

omit [H.Normal] in
include v sz base in
theorem sectionSize_eq (i : ℕ) :
    sectionSize U m R i = Nat.card (Q (derived H (i+1)) (derived H i)) := by
  rw [sectionSize,order_of sz base (v.groups i),order_of sz base (v.groups (i+1))]
  exact LayerModuli.quotient (commutator_le_self _)

end QIso.VectorChain

