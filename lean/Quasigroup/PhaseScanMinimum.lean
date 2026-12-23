import Quasigroup.PhaseScanReturn

/-! The search succeeds by the pigeonhole principle. Minimality excludes every smaller positive overlap, including overlaps away from the base point. -/
set_option autoImplicit false
namespace QIso.PhaseScan
open Subgroup Short Shifts
universe u v w
variable {n m : ℕ} [NeZero n]
set_option maxHeartbeats 650000
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
    {S : List G} {L : List (ZMod n)} {x : X}

variable [DecidableEq X] [Fintype X]

variable (g : G) (S : List G) (x : X)

omit [DecidableEq X] in
theorem return_power : ∃ k : ℕ, 0 < k ∧ k ≤ Fintype.card X ∧ g^k • x = x := by
  have d : ∀ i j : Fin (Fintype.card X+1), i < j → g^i.val • x = g^j.val • x →
      ∃ k : ℕ, 0 < k ∧ k ≤ Fintype.card X ∧ g^k • x = x := by
    intro i j lt e
    refine ⟨j.val-i.val,by omega,by omega,?_⟩
    apply (MulAction.bijective (g^i.val)).injective
    dsimp only
    rw [←mul_smul,←pow_add,Nat.add_sub_of_le (by omega),e]
  obtain ⟨i,j,v,w⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card X+1) => g^i.val • x) (by simp)
  rcases lt_or_gt_of_ne v with lt|gt
  · exact d i j lt w
  · exact d j i gt w.symm

structure First (u : ℕ × X) : Prop where
  pos : 0 < u.1
  small : u.1 ≤ Fintype.card X
  hit : Hit g S x u.1 u.2
  least : ∀ (k : ℕ) (y : X), 0 < k → Hit g S x k y → u.1 ≤ k

theorem minimum : First g S x (overlap g S x) := by
  obtain ⟨k,p,b,e⟩ := return_power g x
  obtain ⟨z,h⟩ := recorded g S x p b (y := x) ⟨start S x,e.symm ▸ start S x⟩
  cases m : (records g S x).argmin Prod.fst with
  | none => exact (List.ne_nil_of_mem h (List.argmin_eq_none.mp m)).elim
  | some u =>
    have t : u ∈ (records g S x).argmin Prod.fst := m
    obtain ⟨a,c,d⟩ := record g S x (List.argmin_mem t)
    have eq : overlap g S x = u := by rw [overlap,m]; rfl
    rw [eq]
    refine ⟨a,c,d,?_⟩
    intro j y pos hit
    by_cases v : j ≤ Fintype.card X
    · obtain ⟨w,r⟩ := recorded g S x pos v hit
      exact List.le_of_mem_argmin r t
    exact c.trans (le_of_not_ge v)

end QIso.PhaseScan

