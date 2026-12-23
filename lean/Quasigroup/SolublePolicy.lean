import Quasigroup.SolubleSection
import Quasigroup.PrimePlan

/-! Supply the entire prime-field interface for soluble images on
positions. No difference tests or external linear estimates are needed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Mixed
open Short Schreier Glue Gluing Tensor Soluble.Linear
universe u v w r t
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    {C : Type w} [Group C] {D : Type r} [Group D]
    [DistribMulAction C M] [DistribMulAction D M]
    {p a b N : ℕ}

variable {I : Type r} (σ : G →* Equiv.Perm I) {X : Type*} [AddCommGroup X]
   [DistribMulAction G M]

variable [Finite G] [Finite I] {member : G → List G → Bool}
    (ok : ∀ g L, member g L = true ↔ g ∈ groupOf L)

def prime (bound : Nat.card I ≤ N) (sol : IsSolvable σ.range)
    (p : ℕ) [Fact p.Prime] (T : Set (Fin 3 → G)) :
    Adic.PrimeSolver.{u,r,v} σ p T := by
  letI := Adic.perm σ (ZMod p)
  intro V _ _ _ R _
  have cyc := (permutation σ (ZMod p) bound).section_of R
  exact affine (prime_killed σ R) cyc (section_soluble σ sol R) ok

variable {K : Type u} [Finite K]

def prepared (τ : G →* Equiv.Perm K) (bound : Nat.card K ≤ N)
    (sol : IsSolvable τ.range) (p a : ℕ) [Fact p.Prime] :
    Adic.Prepared τ p a where
  tests := ∅
  valid := by simp
  solve := prime τ ok bound sol p ∅

def policy [IsSolvable G] {d : ℕ} : Adic.Policy G a d N := by
  intro S _ _ size τ l _ _
  exact prepared (Sims.member_subtype ok (groupOf S)) τ size
    (solvable_of_surjective τ.rangeRestrict_surjective) l a

def withSolubleImages {d : ℕ} (other : Adic.Policy G a d N) :
    Adic.Policy G a d N := by
  intro S I _ size τ l _ low
  by_cases sol : IsSolvable τ.range
  · exact prepared (Sims.member_subtype ok (groupOf S)) τ size sol l a
  exact other S size τ l low

end QIso.Mixed
