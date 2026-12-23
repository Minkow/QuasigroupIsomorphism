import Quasigroup.PrimeCutsPrices

/-! Surjectivity for the simultaneous restriction holds without assuming that the original projections are independent. Every product of local perfect subgroups occurs already before passing to the quotient. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Finest Isolation
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
variable {I : Type u} [Fintype I] (D : I → Input G)
variable (B : ∀ i, (D i).Answer l)

variable {D}
variable (m : volume D ≤ 2^a) (e : Function.Injective (fun i => (D i).p))
  (r : 43 ≤ l) (w : a^8 < 2^((l-14)/2))

include m e r w

theorem independent :
    Independent (projections D B) (fun i => (D i).p) a where
  distinct i j ne := (Nat.coprime_primes (Fact.out : (D i).p.Prime)
    (Fact.out : (D j).p.Prime)).mpr (fun h => ne (e h))
  see i := (D i).see (B i) ((one _ _).trans m)
  target i := (B i).isolated r w

theorem full [Finite G] : Function.Surjective (combined (projections D B)) :=
  (independent B m e r w).onto

theorem simultaneous [Finite G] (H : ∀ i, Subgroup (B i).cut.domain)
    (perfect : ∀ i, Separation.Perfect (H i)) :
    Subgroup.pi Set.univ H ≤ (views (projections D B)).range :=
  (independent B m e r w).simultaneous (fun i => (B i).cut.small) H perfect

theorem result [Finite G] (base : IsSolvable (start D)) :
    Result (projections D B) :=
  Isolation.restrict _ (independent B m e r w) base (fun i => (B i).cut.small)

def sectionOf [Finite G] (base : IsSolvable (start D)) :
    Cut.Section G (∀ i, (B i).W) where
  domain := joint (projections D B)
  map := combined (projections D B)
  onto := full B m e r w
  small := (result B m e r w base).solvable

end QIso.PrimeCuts

