import Quasigroup.RecordProof

/-! Count the attempted comparisons, including those with empty
answers. No correctness assumptions on the callbacks enter this count. -/
set_option autoImplicit false
namespace QIso.Records
open Short Schreier Glue
universe u v w
variable {G : Type u} [Group G]
variable {X : Type v} [MulAction G X]

def Within (m n : ℕ) (R : Run G) :=
  R.nodes + R.comparisons ≤ (m+1)^(n+1) ∧ R.leaves ≤ (max m 1)^n

omit [Group G] in
theorem reject_cost (m n : ℕ) : Within m n (rejected G) := ⟨Nat.zero_le _,Nat.zero_le _⟩

omit [Group G] in
theorem total_children (m n : ℕ) (t : List (Run G)) (ok : ∀ a ∈ t, Within m n a) :
    (t.map Run.nodes).sum + (t.map Run.comparisons).sum ≤ t.length * (m+1)^(n+1) ∧
    (t.map Run.leaves).sum ≤ t.length * (max m 1)^n := by
  induction t with
  | nil => simp
  | cons a t ih =>
    obtain ⟨x,y⟩ := ok a (.head _)
    obtain ⟨p,q⟩ := ih (fun r h => ok r (.tail _ h))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem collected (n : ℕ) (t : List (Run G)) (ok : ∀ a ∈ t, Within t.length n a) :
    Within t.length (n+1) (collect t) := by
  obtain ⟨x,y⟩ := total_children _ _ _ ok
  constructor
  · have a : t.length+1 ≤ (t.length+1)^(n+1) :=
      Nat.le_self_pow (by omega) _
    simp only [collect]
    rw [pow_succ' _ (n+1),Nat.succ_mul]
    omega
  simp only [collect]
  rw [pow_succ']
  exact y.trans (Nat.mul_le_mul_right _ (le_max_left _ _))

variable [DecidableEq X] (T : Procedures G X) (A B : List X) (L : ℕ) (r : G) (S : List G)

theorem terminal_cost (n : ℕ) : Within B.length n (endRun T A B L r S) :=
  ⟨pow_pos (Nat.succ_pos _) _,pow_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)) _⟩

theorem search_cost (n : ℕ) : Within B.length n (search T A B L n r S) := by
  induction n generalizing r S with
  | zero => exact terminal_cost T A B L r S _
  | succ n ih =>
    rw [search]
    cases pivot S L A with
    | none => exact terminal_cost T A B L r S _
    | some x =>
      let c := B.map fun y => follow (T.compare r S x y) (search T A B L n)
      have e : c.length = B.length := by simp [c]
      change Within B.length (n+1) (collect c)
      rw [←e]
      apply collected
      intro a ma
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp ma
      rw [e]
      cases T.compare r S x y with
      | none => exact reject_cost _ _
      | some t => exact ih t.1 t.2

theorem solve_cost (n : ℕ) : Within B.length n (solve T A B L r S n) := by
  rw [solve]
  split
  · exact search_cost T A B L r S n
  exact reject_cost _ _

end QIso.Records
