import Quasigroup.TallyPolynomial
import Quasigroup.FollowBound

/-! Implement the last compression by a packed incremental table. Its sift count grows only linearly in the number of raw input generators, with polynomial additive overhead. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Follow.Tally
open Stack Geometry.ZScale Agenda Equiv
variable {n : ℕ} {ε : ℝ} (h : Ready n (exponent n ε)) (P Q : Table (Fin n))

open Sims.Cache

def raw := combine (referenceTree h P Q)

def compressed := Sims.Cache.finish (Equiv.refl (Fin n)) (raw h P Q)

theorem compressed_eq : compressed h P Q = answer h P Q := by
  rw [compressed,finish_eq _ (U := List.finRange n) (fun _ => List.mem_finRange _)]
  unfold answer raw
  cases combine (referenceTree h P Q) <;> rfl

def testsOf (w : Schreier.State (Perm (Fin n))) : ℕ :=
  match w with
  | none => 0
  | some (_,L) =>
    tests (List.finRange n) n (encode (Equiv.refl (Fin n))).toMonoidHom L

def sifts := testsOf (raw h P Q)

theorem positive (T : Search (Answer (Fin n))) : 1 ≤ T.nodes := by
  cases T <;> simp [Search.nodes]

theorem tests_limit (w : Schreier.State (Perm (Fin n))) (j : ℕ) (p : 0 < j)
    (small : ∀ r L, w = some (r,L) → L.length+1 ≤ j*(Latin.Mode.childLimit n+1))
    (short : ∀ r L, Sims.Cache.finish (Equiv.refl (Fin n)) w = some (r,L) →
      L.length ≤ Latin.Mode.childLimit n) :
    testsOf w ≤ j * individual n := by
  unfold testsOf
  cases e : w with
  | none => exact Nat.zero_le _
  | some y =>
    obtain ⟨r,L⟩ := y
    let g := (encode (Equiv.refl (Fin n))).toMonoidHom
    let V := build (List.finRange n) n g L
    have v : Sims.Cache.finish (Equiv.refl (Fin n)) w = some (r,V.1) := by
      rw [e]
      rfl
    have a : V.1.length ≤ Latin.Mode.childLimit n :=
      short _ _ v
    have u := Sims.Cache.bound (Nat.card_fin _).le Sims.Packed.base L a
    rw [List.length_finRange] at u
    have size := small _ _ e
    rw [individual,mul_add]
    exact u.trans (Nat.add_le_add ((Nat.le_succ _).trans size)
      (Nat.le_mul_of_pos_left _ p))

theorem raw_size {r : Perm (Fin n)} {L : List (Perm (Fin n))}
    (e : raw h P Q = some (r,L)) :
    L.length+1 ≤ (referenceTree h P Q).nodes * (Latin.Mode.childLimit n+1) := by
  unfold raw referenceTree search at e
  unfold referenceTree search Latin.Mode.childLimit
  exact combined_length (setup h (Fintype.card_fin n).le (le_refl coeff))
    (Follow.reference P Q) (root h) coeff e

theorem sifts_bound (hp : 0 < ε) (he : ε ≤ 1/15) :
    sifts h P Q ≤ (referenceTree h P Q).nodes * individual n := by
  apply tests_limit _ _ (positive _) (fun _ _ => raw_size h P Q)
  intro r L v
  change compressed h P Q = _ at v
  rw [compressed_eq] at v
  exact ((Follow.checked hp he h P Q).2.2.2.1 _ _ v).2.2

end QIso.Follow.Tally

