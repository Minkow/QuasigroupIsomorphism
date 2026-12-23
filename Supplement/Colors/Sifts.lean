import Supplement.Colors.Search

/-!
# The length of the merge and its sift count

The board returns up to six squared logarithms of generators per leaf.
Working with this bound directly avoids a separate compression at each
leaf. One comparison per leaf and the final packed sift fit in the
existing polynomial allowance.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Colors
open Equiv Short Schreier Glue Follow Agenda Geometry KnownBoard PrimeCuts Clifford
open Latin.Mode Sims.Cache
universe v
set_option synthInstance.maxSize 21000
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 4400000
variable {n c : ℕ} {ε : ℝ} {X : Type} [Fintype X] [MulAction (Perm (Fin n)) X]
  {Z : Type v} (law : Laws.{0} c) (w : FibreScale.Ready n c ε) (P Q : Table (Fin n))
  (f h : X → Z) (cap : Nat.card X ≤ NameBoard.limit n ε)

def calls := (ledger law w P Q f h cap).length

def sifts := Tally.testsOf (raw law w P Q f h cap)

theorem input_size {r : Perm (Fin n)} {L : List (Perm (Fin n))}
    (e : raw law w P Q f h cap = some (r,L)) :
    L.length+1 ≤ calls law w P Q f h cap * (6*costLog n^2+1) := by
  have a := Records.join_length (states law w P Q f h cap)
    (fun s m x t => compact_state law w P Q f h cap m x.1 x.2 t) e
  rwa [states,List.length_map] at a

theorem price_sift (size : 2 ≤ n) :
    (6*costLog n^2+2)+(n*n+childLimit n)*width (n*n) (childLimit n) ≤ Tally.overhead n := by
  have b : costLog n^2 ≤ childLimit n := by
    rw [costLog,childLimit,pow_two]
    exact Nat.mul_le_mul_left _ (by omega)
  have m : 6 ≤ 6*n^2 := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
  have i : 6*costLog n^2+2 ≤ 6*(childLimit n+1) := by omega
  have r : childLimit n ≤ finalLimit n :=
    (Nat.mul_le_mul_left _ (show n.log2+2 ≤ n.log2+3 by omega)).trans (Nat.le_add_left _ _)
  have d : n*n ≤ 3*n*(3*n) := by gcongr <;> omega
  dsimp only [Tally.overhead,width]
  exact Nat.add_le_add (i.trans (Nat.mul_le_mul_right _ m))
    (Nat.mul_le_mul (Nat.add_le_add d r) (Nat.add_le_add r
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ d) (Nat.add_le_add_right d _))))

theorem sift_bound {j m : ℕ} (size : 2 ≤ n) (pos : 1 ≤ m) (b : j ≤ m)
    (s : State (Perm (Fin n)))
    (raw_size : ∀ r L, s = some (r,L) → L.length+1 ≤ j*(6*costLog n^2+1))
    (small : ∀ r L, Sims.Cache.finish (Equiv.refl (Fin n)) s = some (r,L) →
      L.length ≤ childLimit n) :
    j + Tally.testsOf s ≤ m * Tally.overhead n := by
  apply le_trans _ (Nat.mul_le_mul_left _ (price_sift size))
  rw [mul_add]
  unfold Tally.testsOf
  cases e : s with
  | none =>
    exact (b.trans (Nat.le_mul_of_pos_right _ (show 0 < 6*costLog n^2+2 by omega))).trans
      (Nat.le_add_right _ _)
  | some y =>
    obtain ⟨r,L⟩ := y
    let B := build (List.finRange n) n (encode (Equiv.refl (Fin n))).toMonoidHom L
    have a : Sims.Cache.finish (Equiv.refl (Fin n)) s = some (r,B.1) := by
      rw [e]
      rfl
    have u := Sims.Cache.bound (Nat.card_fin _).le Sims.Packed.base L
      (show B.1.length ≤ childLimit n from small _ _ a)
    rw [List.length_finRange] at u
    have i := (Nat.le_succ _).trans (raw_size _ _ e)
    apply le_trans (Nat.add_le_add_left u _)
    rw [←add_assoc]
    apply Nat.add_le_add _ (Nat.le_mul_of_pos_left _ pos)
    have l := Nat.add_le_add b (i.trans (Nat.mul_le_mul_right _ b))
    exact l.trans_eq (by rw [add_comm, ←Nat.mul_succ])

theorem sifts_and_calls :
    calls law w P Q f h cap + sifts law w P Q f h cap ≤
      (Rebuilt.search law w P Q).nodes * Tally.overhead n :=
  sift_bound w.core.big (Tally.positive _) (length law w P Q f h cap)
    (raw law w P Q f h cap) (fun _ _ e => input_size law w P Q f h cap e)
    (fun _ _ e => (short law w P Q f h cap e).2.2)

end QIso.Supplement.Colors
