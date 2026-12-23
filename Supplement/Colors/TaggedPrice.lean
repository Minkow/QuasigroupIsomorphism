import Supplement.Colors.TaggedAnswer
import Quasigroup.TallyLatin

/-!
# Charging all normalized calls and the final tagged compression

The outgoing generator list is short because the stabilizer of the
colors is a subgroup of the uncolored group. The incoming list includes
the changes of coset representatives.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Colors.Tagged
open Equiv Short Schreier Glue Follow KnownBoard Latin Miller Sims.Cache
universe v
set_option synthInstance.maxSize 21000
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 4400000
variable {n c : ℕ} {ε : ℝ} {X : Type} [Fintype X] [MulAction (Perm (Point (Fin n))) X]
  {Z : Type v} (law : Laws.{0} c) (w : FibreScale.Ready n c ε) (P Q : Table (Fin n))
  (a : Fin n × Fin n) (m : Mode) (f h : X → Z) (cap : Nat.card X ≤ NameBoard.limit n ε)

def siftsOf (s : State (Perm (Point (Fin n)))) :=
  match s with
  | none => 0
  | some (_,L) => tests (List.finRange (3*n)) (3*n) (encode (Mode.tagged n)).toMonoidHom L

theorem input_size {r : Perm (Point (Fin n))} {L : List (Perm (Point (Fin n)))}
    (e : raw law w P Q a m f h cap = some (r,L)) :
    L.length+1 ≤ m.calls n * (Mode.childLimit n+1) := by
  have len : (children law w P Q a m f h cap).length = m.calls n := by
    rw [children,List.length_map,Mode.size]
  rw [←len]
  apply Records.join_length _ _ e
  intro s t x h'
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp t
  exact send_short law w P Q a f h cap i (r := x.1) (L := x.2) h'

theorem sift_bound (s : State (Perm (Point (Fin n))))
    (input : ∀ r L, s = some (r,L) → L.length+1 ≤ m.calls n * (Mode.childLimit n+1))
    (output : ∀ r L, finish (Mode.tagged n) s = some (r,L) → L.length ≤ Mode.finalLimit n) :
    siftsOf s ≤ m.ceiling n := by
  unfold siftsOf
  cases e : s with
  | none => exact Nat.zero_le _
  | some y =>
    obtain ⟨r,L⟩ := y
    let x := build (List.finRange (3*n)) (3*n) (encode (Mode.tagged n)).toMonoidHom L
    have v : finish (Mode.tagged n) s = some (r,x.1) := by
      rw [e]
      rfl
    have t := Sims.Cache.bound (Nat.card_fin _).le Sims.Packed.base L (output _ _ v)
    rw [List.length_finRange] at t
    exact le_trans t (Nat.add_le_add_right ((Nat.le_succ _).trans (input _ _ e)) _)

theorem compression : siftsOf (raw law w P Q a m f h cap) ≤ Tally.overhead n :=
  (sift_bound m _ (fun _ _ => input_size law w P Q a m f h cap)
    (fun _ _ e => (short law w P Q a m f h cap e).2.2)).trans (Tally.post m)

theorem sum_bound {I : Type} (t : I → ℕ) (l : List I) {b : ℝ} {r : ℕ}
    (a : ∀ i, (t i : ℝ) * (r : ℝ) ≤ b) :
    ((l.map t).sum : ℝ) * (r : ℝ) ≤ (l.length : ℝ) * b := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_add,
      Nat.cast_one,add_mul,add_mul,one_mul,add_comm (_ * b)]
    exact add_le_add (a i) ih

def spent := ((m.menu (standard n)).map fun e => (query law w P Q a f h cap e).2).sum

def aggregate := spent law w P Q a m f h cap + siftsOf (raw law w P Q a m f h cap)

theorem aggregate_bound :
    (aggregate law w P Q a m f h cap : ℝ) ≤ Rebuilt.limit n c ε := by
  have pn : 0 < n := lt_of_lt_of_le (by decide) w.core.big
  have pos : 0 < m.calls n := Nat.mul_pos (by cases m <;> decide) (pow_pos pn _)
  let t := fun e : Entry (Fin n) => (query law w P Q a f h cap e).2
  let l := m.menu (standard n)
  have len : l.length = m.calls n := m.size
  have b : aggregate law w P Q a m f h cap ≤ (l.map fun i => t i + Tally.overhead n).sum := by
    rw [Tally.sum_pad t _ l,len]
    exact Nat.add_le_add_left ((compression law w P Q a m f h cap).trans
      (Nat.le_mul_of_pos_left _ pos)) _
  apply (Nat.cast_le.mpr b).trans
  have v := sum_bound (fun i => t i + Tally.overhead n) l (query_charge law w P Q a f h cap m)
  rw [len,mul_comm _ (Rebuilt.limit n c ε)] at v
  exact le_of_mul_le_mul_right v (by exact_mod_cast pos)

end QIso.Supplement.Colors.Tagged
