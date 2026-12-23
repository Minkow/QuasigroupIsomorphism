import Quasigroup.CacheSelect

/-! One call to completion pays for at most one final pass plus one pass per newly stored residual. Full lengths of candidate lists are charged, including untested suffixes. -/
set_option autoImplicit false
namespace QIso.Sims.Cache
open Short Schreier
universe u v w
variable {A : Type u} [Group A] {G : Type v} [Group G] {X : Type w}
  [MulAction G X] [DecidableEq X] (U : List X) (b : ℕ) (f : A →* G)

theorem grows (S T : List G) (k : ℕ) :
    T.length ≤ (completeTable U S k T).length := by
  induction k generalizing T with
  | zero => exact le_rfl
  | succ k ih =>
    rw [completeTable]
    cases failure U S T with
    | none => exact le_rfl
    | some r => exact (Nat.le_succ _).trans (ih (r::T))

def width (m a : ℕ) := a + 2*m*(m+1)

theorem pass {S : List G} {m a : ℕ} (s : S.length ≤ a) (k : ℕ) (T : List G)
    (bound : (completeTable U S k T).length ≤ m) :
    volume U S k T + T.length * width m a ≤
      ((completeTable U S k T).length + 1) * width m a := by
  induction k generalizing T with
  | zero => simp [volume,completeTable,add_mul]
  | succ k ih =>
    have r := (grows U S T (k+1)).trans bound
    have c : (candidates S T).length ≤ width m a := by
      rw [count,width]
      exact Nat.add_le_add s (Nat.mul_le_mul (Nat.mul_le_mul_left _ r) (Nat.succ_le_succ r))
    rw [volume,completeTable]
    rw [completeTable] at bound
    cases h : failure U S T with
    | none => simp only [Nat.succ_mul,add_zero]; omega
    | some y =>
      rw [h] at bound
      have q := ih (y::T) bound
      rw [List.length_cons,Nat.succ_mul] at q
      dsimp only
      omega

end QIso.Sims.Cache

