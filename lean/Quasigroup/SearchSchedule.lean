import Quasigroup.SearchAlgebra

/-! Restart only after growing the free subgroup. Each such restart
at least doubles its order. The returned list records the algebra scans. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble.Search
open Subgroup Linear Cross
universe u v w r
variable {G : Type u} [Group G] {Q : Type v} [Group Q] {π : G →* Q}
    {B L U X Z : Subgroup G} {A R : Subgroup Q}
    {M : Type w} [AddCommGroup M] {ρ : Rep G M} {N a p b : ℕ}

open Short Schreier
variable {J : Type r} [Group J] {S T V : List J}

variable {s : Source J G b}

variable [Finite J] [Finite G] [IsSolvable G] [Finite M] [Nontrivial M]

variable [Fact p.Prime] (faith : Function.Injective ρ) (size : Cross.Small M p a)
    (cycle : Powers ρ N)

structure Run (s : Source J G b) (ρ : Rep G M) (N a k : ℕ) where
  answer : Answer ρ N a
  scans : List (List J)
  short : ∀ W ∈ scans, W.length ≤ b
  count : scans.length ≤ k

def repeatPass (k : ℕ) (V : List J) (f : Free s ρ V)
    (room : N < 2^k * Nat.card (s.image V)) : Run s ρ N a k := by
  induction k generalizing V with
  | zero =>
    rw [pow_zero,one_mul] at room
    exact (room.not_ge (free_size f cycle)).elim
  | succ k ih =>
    have t := result f size cycle
    cases e : s.round V N a with
    | none =>
      rw [e,PassResult] at t
      exact ⟨.small t,[],fun _ m => (List.not_mem_nil m).elim,Nat.zero_le _⟩
    | some W =>
      rw [e,PassResult] at t
      letI := t.normal
      let d := abelian ρ (commuting t.ab)
      match scan d size.kills a size.size with
      | .kernels q =>
        exact ⟨answer_of_atom q.atom d (normalized ρ _) all_commute,[W],
          fun _ m => (List.mem_singleton.mp m).symm ▸ t.short,Nat.succ_pos _⟩
      | .field field =>
        have step : N < 2^k * Nat.card (s.image W) := by
          rw [pow_succ,mul_assoc] at room
          exact room.trans_le (Nat.mul_le_mul_left _ (Short.doubles t.bigger))
        let y := ih W ⟨t.normal,t.ab,field.free faith,t.short⟩ step
        refine ⟨y.answer,W::y.scans,?_,Nat.succ_le_succ y.count⟩
        intro U m
        rcases List.mem_cons.mp m with rfl|r
        · exact t.short
        exact y.short U r

def search (s : Source J G b) : Run s ρ N a (Nat.log 2 N+1) :=
  repeatPass faith size cycle _ [] (begin_free s ρ)
    ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).trans_le
      (Nat.le_mul_of_pos_right _ Nat.card_pos))

theorem matrix_count (s : Source J G b) (W : List J)
    (m : W ∈ (search faith size cycle s).scans) :
    (s.matrices ρ W).length ≤ 2*b := by
  rw [s.matrices_count]
  exact Nat.mul_le_mul_left _ ((search faith size cycle s).short W m)

end QIso.Soluble.Search
