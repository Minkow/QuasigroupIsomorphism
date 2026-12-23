import Quasigroup.IsolationBoards
import Quasigroup.JoinLength

/-! Compress each successful branch inside the restricted group, merge by differences of representatives, and compress the final answer in the original group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Isolation
open Subgroup Short Schreier Glue Shifts
universe u v w z
variable {G : Type u} [Group G] {W : Type u} [Group W] {π : G →* W}
    {H U : Subgroup G} {p l a b : ℕ}
variable {S : List G} {test : G → Bool} {member : G → List G → Bool}

variable (member : G → List G → Bool) (D : Board G)
    (solve : ∀ r : G, (restrictBoard H D r).Answer) (q : Tour H b)

def subtest (H : Subgroup G) (x : H) (L : List H) := member x.val (L.map H.subtype)

variable {member} (ok : ∀ g L, member g L = true ↔ g ∈ groupOf L)

def smallSolve (r : G) : (restrictBoard H D r).Answer :=
  let z := solve r
  ⟨Soluble.shrink (subtest member H) z.val,
    fun x => (z.property x).trans (Soluble.shrink_eq (Sims.member_subtype ok H) z.val x).symm⟩

def pack := q.reps.map (branch D (smallSolve D solve ok))

theorem count : (pack D solve q ok).length ≤ b := by
  rw [pack,List.length_map]
  exact q.few

def joined := Records.join (pack D solve q ok)

def answer : D.Answer :=
  ⟨Soluble.shrink member (joined D solve q ok),fun u =>
    (union D (smallSolve D solve ok) q u).trans (Soluble.shrink_eq ok _ _).symm⟩

variable [Finite G] {r : G} {L : List G}

theorem output_length (mass : Nat.card G ≤ 2^a) (e : (answer D solve q ok).val = some (r,L)) :
    L.length ≤ a :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((Soluble.short_reply ok _ e).trans mass)

theorem branch_length (mass : Nat.card G ≤ 2^a) {t : G} {x : G × List G}
    (h : branch D (smallSolve D solve ok) t = some x) : x.2.length ≤ a := by
  have s := Sims.member_subtype ok H
  dsimp only [branch,Records.shift,Sims.push,smallSolve] at h
  cases e : Soluble.shrink (subtest member H) (solve t).val with
  | none => rw [e] at h; contradiction
  | some w =>
    obtain ⟨u,S⟩ := w
    rw [e,Option.map_some,Option.map_some,Option.some.injEq] at h
    rw [←h,List.length_map]
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Soluble.short_reply s _ e).trans
        ((Nat.card_le_card_of_injective _ H.subtype_injective).trans mass))

theorem joined_length (mass : Nat.card G ≤ 2^a) (e : joined D solve q ok = some (r,L)) :
    L.length + 1 ≤ b*(a+1) := by
  refine (Records.join_length _ ?_ e).trans (Nat.mul_le_mul_right _ (count D solve q ok))
  intro u h x m
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
  exact branch_length D solve ok mass m

end QIso.Isolation

