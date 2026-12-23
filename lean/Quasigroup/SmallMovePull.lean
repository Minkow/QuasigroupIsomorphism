import Quasigroup.SmallMoveTour

/-! Preimage of a derived subgroup using an ambient base, a quotient base and a Boolean test in the quotient. The kernel list is constructed by prefix sifting. -/
set_option autoImplicit false
namespace QIso.SmallMove
open Subgroup Short Schreier Isolation
universe u v w t
variable {G : Type u} [Group G] {W : Type v} [Group W] {π : G →* W}
  {H : Subgroup W} {T K S : List G} {n q b : ℕ}
set_option maxHeartbeats 400000

variable {X : Type w} {Y : Type t} [MulAction W X] [MulAction G Y]
  [DecidableEq X] [DecidableEq Y] (V : List Y) (m : ℕ) (A : List G)

variable (π : G →* W) (U : List X)

def inputPairs (f : W → Bool) (n : ℕ) :=
  let B := shortKeys V m A
  let K := (Sims.lifter π U V m B).kernel
  let T := (cross V m A (fun g => f (π g)) n).2
  seeds T K

def pull (f : W → Bool) (n q : ℕ) : List G :=
  NormalList.compute (Sims.member V m) (shortKeys V m A) (inputPairs V m A π U f n) q

variable [Finite G] [Finite W] [Finite Y] [Finite X] (bg : Sims.Base (⊤ : Subgroup G) V)
    (bw : Sims.Base (⊤ : Subgroup W) U)
    (deg : Nat.card X + Nat.card Y ≤ m) (gen : groupOf A = ⊤)
    (onto : Function.Surjective π) (ord : Nat.card G ≤ 2^q)
    {f : W → Bool} (ok : ∀ w, f w = true ↔ w ∈ H) (size : ⁅H,H⁆.index ≤ n)
include bg bw deg gen onto ord ok size

theorem pull_exact [⁅H,H⁆.Normal] :
    let P := inputPairs V m A π U f n
    let L := pull V m A π U f n q
    groupOf L = ⁅H,H⁆.comap π ∧ 2^L.length ≤ Nat.card G ∧
    P.length ≤ q^2 + (U.length+V.length)*m := by
  have dy : Nat.card Y ≤ m := by omega
  have a := short_gen V m A bg dy gen
  have s : (H.comap π).index ≤ n := by
    rw [index_comap_of_surjective _ onto]
    exact (index_antitone (commutator_le_self H)).trans size
  have ans := cross_exact V m A bg dy gen (fun g => ok (π g)) s
  have ker := (Sims.lifter_exact π U V deg bw bg (shortKeys V m A)).kernel
  rw [a,top_inf_eq] at ker
  have h := seeds_exact onto ans.2.2.1 ker
  have u : Nat.card G < 2^(q+1) := ord.trans_lt
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  obtain ⟨c,r⟩ := NormalList.exact (Sims.decides dy bg) a q u (inputPairs V m A π U f n)
  have z := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (ans.2.2.2.trans ord)
  refine ⟨c.trans h,r,?_⟩
  dsimp only [inputPairs]
  rw [seeds_length]
  exact Nat.add_le_add (Nat.pow_le_pow_left z _) (Sims.kernel_length π U V m _)

end QIso.SmallMove

