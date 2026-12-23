import Quasigroup.VectorChainWalk
import Quasigroup.VectorChainSupply

/-! Pass a common size budget down the same recursion. Only the bound at the final depth needs to be supplied. Each solver acts on the actual subgroup returned above it. -/
set_option autoImplicit false
namespace QIso.VectorChain
open Short Shifts FlagScan Separation VectorModel
universe u
variable {G : Type u} [Group G] {H N : Subgroup G} {S : List G}
    {P : Finset ℕ} {d : ℕ} (cap : Cap P d)
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 140000
open Subgroup Schreier NormalSection
variable {b : ℕ} {R : List (List G)} [H.Normal] (v : KernelScan.Valid H b R)
    (power : ∀ g ∈ H, g^common P d = 1)
variable [Finite G] {member : G → List G → Bool}
    (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    {cost : ℕ → ℕ} (small : ∀ i, Small ⊤ (derived H i) (cost i))
variable (gen : groupOf S = ⊤)
variable {n : ℕ → ℕ}
    (quot : ∀ i, n i = Nat.card (Q (derived H (i+1)) (derived H i)))
set_option synthInstance.maxSize 8192

variable {z M : ℕ} (pol : Adic.Policy G z d M) (room : Nat.card G ≤ 2^z)

noncomputable def input (i : ℕ) (A : Stage G) (fix : A.board.Fixed (derived H (i+1)))
    (f : (A.board.X → ℕ) → G → Bool) (eq : f = A.equal) (p : A.board.degree ≤ M) :
    (hop cap v power ok small gen quot i A fix f eq).route.need := by
  rw [hop]
  split
  · exact PUnit.unit
  · exact supply cap ok A (n i) (LayerModuli.lower cap _ (factor power i) (quot i))
      (v.groups i) fix (small i) pol room p

noncomputable def funding (i : ℕ) (A : Stage G) (fix : A.board.Fixed (derived H i))
    (f : (A.board.X → ℕ) → G → Bool) (eq : f = A.equal)
    (limit : A.board.weight (P.card*d) ^ (9^i) ≤ M) :
    (walk cap v power ok small gen quot i A fix f eq).route.need := by
  induction i generalizing A with
  | zero =>
    rw [walk]
    exact PUnit.unit
  | succ i ih =>
    rw [walk]
    let l := hop cap v power ok small gen quot i A fix f eq
    have step : l.last.board.weight (P.card*d) ^ (9^i) ≤ M := by
      have u := Nat.pow_le_pow_left l.route.size (9^i)
      rw [pow_one,←pow_mul,←pow_succ'] at u
      exact u.trans limit
    have p : A.board.degree ≤ M :=
      (show A.board.degree ≤ A.board.weight (P.card*d) by unfold Board.weight; omega).trans
        ((Nat.le_self_pow (by positivity : 9^(i+1) ≠ 0) _).trans limit)
    exact (input cap v power ok small gen quot pol room i A fix f eq p,
      ih l.last l.route.fixed l.test l.good step)

noncomputable def usePolicy (A : Stage G)
    (limit : A.board.weight (P.card*d) ^ (9^R.length) ≤ M) :
    (compile cap v power ok small gen quot A).route.need :=
  funding cap v power ok small gen quot pol room R.length A (first v A) A.equal rfl limit

end QIso.VectorChain

