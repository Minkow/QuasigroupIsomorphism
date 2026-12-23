import Quasigroup.DivisionKernel

/-! Count one edge scan per growth step. The counter includes
the last unsuccessful scan and is insensitive to excess fuel. -/
set_option autoImplicit false
namespace QIso.Schreier
open Short
universe u
variable {G : Type u} [Group G]

def scans (test : G → Bool) (S : List G) : ℕ → List G → ℕ
  | 0, _ => 0
  | n+1, T =>
    match next test S T with
    | none => 1
    | some x => scans test S n (x::T) + 1

theorem scanned (test : G → Bool) (S T : List G) (b : ℕ) :
    T.length + scans test S b T ≤ (grow test S b T).length + 1 := by
  induction b generalizing T with
  | zero => simp [grow,scans]
  | succ b ih =>
    rw [grow,scans]
    cases e : next test S T with
    | none => exact le_rfl
    | some x =>
      have q := ih (x::T)
      rw [List.length_cons,add_assoc,add_comm 1] at q
      exact q

theorem checks_le {test : G → Bool} {S : List G} {K : Subgroup G} {b n : ℕ}
    (ok : ∀ g, test g = true ↔ g ∈ K)
    (safe : Small (groupOf S) K b) (size : Small (groupOf S) K n) :
    scans test S b [1] ≤ n := by
  have f := (closed ok safe).1
  have t := scanned test S [1] b
  change 1 + _ ≤ (tour test S b).length + 1 at t
  rw [add_comm 1] at t
  exact (Nat.le_of_succ_le_succ t).trans (size _ f.inside f.unique)

end QIso.Schreier

set_option autoImplicit false
namespace QIso.Soluble
open Short Schreier Finset
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
variable [DecidableEq X] {S : List G} {D : Finset X} {R : Finset (X × X)}

theorem split_scans (p : Division S D R)
    {β n : ℕ} (bound : Bound S X β n) (h : D.card ≤ n) :
    scans (fixes D R) S ((blocks D R).card^(blocks D R).card) [1] ≤
      (blocks D R).card^β :=
  checks_le p.test (fun T s q => (p.small T s q).trans p.universal)
    (fun T s q => (p.small T s q).trans (bound S le_rfl D R h p))

end QIso.Soluble
