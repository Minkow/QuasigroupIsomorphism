import Quasigroup.RowActions
import Quasigroup.LayerSize

/-! The whole homogeneous recursion on a fixed batch family. Its
tree counts both children of every split, every unary restriction,
and even a trivial product reached by a last restriction. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Family
open Finset Active
universe u v w t r
variable {α : Type u} [Fintype α] {P : Table α} {V : Family P} {a h : ℕ}
    {K : V.Names → Type v} [∀ i, Group (K i)]
    {M : V.Names → Type w} [∀ i, Group (M i)]

inductive Tree : {K : V.Names → Type v} → [∀ i, Group (K i)] →
    [∀ i, Finite (K i)] → V.Groups a K → ℕ → Prop where
  | trivial {K : V.Names → Type v} [∀ i, Group (K i)] [∀ i, Finite (K i)]
      {A : V.Groups a K} (keeps : Maintains A) (done : size K = 1) : Tree A 1
  | leaf {K : V.Names → Type v} [∀ i, Group (K i)] [∀ i, Finite (K i)]
      {A : V.Groups a K} (keeps : Maintains A) (pos : 1 < size K) (full : A.Full)
      (endCase : entire K) : Tree A 1
  | shrink {K : V.Names → Type v} [∀ i, Group (K i)] [∀ i, Finite (K i)]
      {A : V.Groups a K} {n : ℕ} (keeps : Maintains A) (pos : 1 < size K)
      (bad : ¬A.Full) (child : Tree A.cut n) : Tree A (n+1)
  | branch {K : V.Names → Type v} [∀ i, Group (K i)] [∀ i, Finite (K i)]
      {A : V.Groups a K} {m n : ℕ} (keeps : Maintains A) (pos : 1 < size K)
      (full : A.Full) (proper : ¬entire K)
      (coarse : Tree (A.coarse (π K)) m) (fine : Tree (A.region (incl K)) n) :
      Tree A (m+n+1)

theorem stratify {W : V.Names → Type v} [∀ i, Group (W i)] [∀ i, Finite (W i)]
    (B : V.Groups a W) (ok : Maintains B) : ∃ n, Tree B n := by
  by_cases pos : 1 < size W
  · by_cases full : B.Full
    · by_cases done : entire W
      · exact ⟨_,.leaf ok pos full done⟩
      obtain ⟨m,left⟩ := stratify (B.coarse (π W)) (ok.project (prime W) _ (fun i => ker i) full)
      obtain ⟨n,right⟩ := stratify (B.region (incl W)) (ok.restrict _ (fun _ => Subtype.val_injective))
      exact ⟨_,.branch ok pos full done left right⟩
    obtain ⟨n,small⟩ := stratify B.cut (ok.restrict B.emb (fun _ => Subtype.val_injective))
    exact ⟨_,.shrink ok pos full small⟩
  exact ⟨_,.trivial ok (le_antisymm (not_lt.mp pos) Nat.card_pos)⟩
termination_by size W
decreasing_by
  · exact (children pos done).1.2
  · exact (children pos done).2.2
  · exact B.decrease full

theorem Tree.cost [∀ i, Finite (K i)] {A : V.Groups a K} {n : ℕ} (t : Tree A n) :
    (size K = 1 ∧ n = 1) ∨ 2^(n+1) ≤ size K ^ 3 := by
  induction t with
  | trivial _ done => exact .inl ⟨done,rfl⟩
  | leaf _ pos _ _ =>
    exact .inr (le_trans (show 2^(1+1) ≤ 2^3 by decide) (Nat.pow_le_pow_left pos _))
  | @shrink L _ _ B n _ pos bad _ ih =>
    right
    rcases ih with ⟨_,rfl⟩|bound
    · exact Nat.pow_le_pow_left pos _
    rw [pow_succ']
    refine (Nat.mul_le_mul_left 2 bound).trans ?_
    have e := Nat.pow_le_pow_left (B.half bad) 3
    rw [mul_pow] at e
    exact (Nat.mul_le_mul_right _ (show 2 ≤ 2^3 by decide)).trans e
  | @branch L _ _ B m n _ pos _ proper _ _ left right =>
    obtain ⟨⟨x,_⟩,y,_⟩ := children pos proper
    right
    rcases left with ⟨e,_⟩|left
    · exact (x.ne' e).elim
    rcases right with ⟨e,_⟩|right
    · exact (y.ne' e).elim
    rw [show m+n+1+1 = m+1+(n+1) by omega,pow_add,size_split (K := L),mul_pow]
    exact Nat.mul_le_mul left right

theorem Actions.tree [∀ i, Finite (K i)] {A : V.Groups a K} (s : Actions A) :
    ∃ n, Tree A n ∧ n ≤ 1 + 3 * Nat.log2 (size K) := by
  obtain ⟨n,t⟩ := stratify A s.forcing
  refine ⟨n,t,?_⟩
  rcases t.cost with ⟨_,rfl⟩|cost
  · omega
  have q := Nat.lt_log2_self (n := size K)
  have h := lt_of_le_of_lt cost (Nat.pow_lt_pow_left q (show 3 ≠ 0 by decide))
  rw [← pow_mul] at h
  have le := (Nat.pow_lt_pow_iff_right (show 1 < 2 by decide)).mp h
  omega

end QIso.Glue.Family
