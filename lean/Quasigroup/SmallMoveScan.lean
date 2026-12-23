import Quasigroup.SmallMoveFilter
import Quasigroup.SmallMoveWidth

/-! A concrete scan on prime-field actions. It takes generators, a basis as an array of vectors, the characteristic and the rank cutoff. Membership tests and orders use only the supplied action. -/
set_option autoImplicit false
namespace QIso.SmallMove
open Subgroup Short Schreier Glue
universe u v w
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    {S W : List G} {U : List X} {b n a s p : ℕ}

open Tensor Numbering
variable [DecidableEq X]
variable [DecidableEq G] {l : ℕ}

def space (p : ℕ) (u : Fin a → X) :=
  (words (List.finRange p) a).map fun c => ∑ i, (c i).val • u i

omit [DecidableEq X] in
theorem space_length (p : ℕ) (u : Fin a → X) :
    (space p u).length = p^a := by simp [space,word_count]

omit [DecidableEq X] in
theorem space_covers [Fact p.Prime] [Module (ZMod p) X]
    (e : Module.Basis (Fin a) (ZMod p) X) (x : X) : x ∈ space p (fun i => e i) := by
  refine List.mem_map.mpr ⟨(fun i => (⟨(e.repr x i).val,ZMod.val_lt _⟩ : Fin p)),
    all_words List.mem_finRange _,?_⟩
  simpa only [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_zmod_val] using e.sum_repr x

def fuel (p a : ℕ) := Nat.log 2 (p^(a^2))

def scan (p l : ℕ) (u : Fin a → X) (S : List G) :=
  let A := List.ofFn u
  let mem := Sims.member A (p^a)
  let score := fun T => number mem (p^a) T A
  -- The order comparison must precede construction of the arrays in strict evaluation.
  if score S ≤ p^(l^2) then [] else
    let W := pool (space p u) p (width a l) u S
    let T := pick score (p^(l^2/2)) (candidates mem S W (fuel p a))
    if p^(l^2) < centralSize mem W.length T then T else []

variable [Fact p.Prime] [Module (ZMod p) X] [Finite X]
    (e : Module.Basis (Fin a) (ZMod p) X)
    (base : Sims.Base (⊤ : Subgroup G) (List.ofFn (fun i => e i)))
    (gen : groupOf S = ⊤)

include e in
theorem degree :
    Nat.card X ≤ p^a := (Sims.size (space_covers e)).trans_eq (space_length p _)

include base gen in
theorem scan_correct [Finite G] (size : Nat.card G ≤ p^(a^2))
    (high : p^(l^2) < Nat.card G →
      ∃ N, Access N (pool (space p (fun i => e i)) p (width a l) (fun i => e i) S)
        (p^(l^2/2)) (p^(l^2))) :
    groupOf (scan p l (fun i => e i) S) = Cut.residual (p^(l^2)) (⊤ : Subgroup G) ∧
    (scan p l (fun i => e i) S).length ≤ fuel p a := by
  have room : Nat.card G < 2^(fuel p a + 1) :=
    size.trans_lt (Nat.lt_pow_succ_log_self (by decide) _)
  have o := recover_exact (Sims.decides (degree e) base) gen room (order (degree e) base)
    (stable_pool (fun i => e i) (space_covers e) base gen (width a l)) high
  exact ⟨o.1,o.2.1⟩

end QIso.SmallMove

