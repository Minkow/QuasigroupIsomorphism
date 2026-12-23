import Quasigroup.SiftCost

/-! Prepare a membership table once, then answer each query without rebuilding the strong generators. The count is for all candidates in preparation and all possible list reads at query time. -/
set_option autoImplicit false
namespace QIso.Sims
open Short
universe u v
variable {G : Type u} [Group G] {X : Type v} [MulAction G X] [DecidableEq X]
    {U : List X} {S : List G} {b : ℕ}

structure Reader (G : Type u) (X : Type v) where
  points : List X
  keys : List G

def prepare (U : List X) (b : ℕ) (S : List G) : Reader G X := ⟨U,table U b S⟩

def Reader.test (R : Reader G X) (g : G) := (sift R.points R.keys g).isNone

theorem prepare_exact [Finite X] (size : Nat.card X ≤ b) (base : Base (⊤ : Subgroup G) U)
    (g : G) : (prepare U b S).test g = true ↔ g ∈ groupOf S :=
  decides size base g S

theorem prepare_keys (U : List X) (b : ℕ) (S : List G) :
    (prepare U b S).keys.length ≤ U.length*b := length U b S

def reads : List X → List G → G → ℕ
  | [], _, _ => 0
  | x::U, T, g =>
    T.length+1 + match lookup x T g with
    | none => 0
    | some t => T.length + reads U (below x T) (t⁻¹*g)

theorem reads_le (U : List X) (T : List G) (g : G) :
    reads U T g ≤ U.length*(2*T.length+1) := by
  induction U generalizing T g with
  | nil => simp [reads]
  | cons x U ih =>
    rw [reads,List.length_cons,Nat.succ_mul]
    cases lookup x T g with
    | none => simp; omega
    | some t =>
      have r := ih (below x T) (t⁻¹*g)
      have m : (below x T).length ≤ T.length := List.length_filter_le _ _
      have u := r.trans (Nat.mul_le_mul_left U.length
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 m) 1))
      exact (Nat.add_le_add_left (Nat.add_le_add_left u T.length) (T.length+1)).trans (by omega)

theorem prepared_reads (U : List X) (b : ℕ) (S : List G) (g : G) :
    reads U (prepare U b S).keys g ≤ U.length*(2*(U.length*b)+1) :=
  (reads_le ..).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (prepare_keys U b S)) _))

end QIso.Sims

