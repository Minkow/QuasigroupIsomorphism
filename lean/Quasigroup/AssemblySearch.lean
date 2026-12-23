import Quasigroup.AssemblyHistory

/-! Run one ordinary search per type pair. Its point and tuple conclusions use a union over all the live target lists for this very pair. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Assembly
open Finset Fourier Shifts Cluster
universe u v w s t i j l
variable {I : Type v} {V : I → Type w} [∀ i, AddCommGroup (V i)]
  (p : I → ℕ) [∀ i, Fact (Nat.Prime (p i))]
open Numbering
variable {S : Finset (Token (V := V) p)} {n : I → I → ℕ} {g r : ℕ}
  {B : ∀ i j, Fin (n i j) → Matrix (V := V) p i j}
open Numbering.Paper
variable {T d b : ℕ}
variable [Fintype I] [DecidableEq I] [∀ i, Fintype (V i)]
variable {W : I → Type t} [∀ i, AddCommGroup (W i)] [∀ i, Fintype (W i)]
  {U : Finset (Token (V := W) p)}
variable {Z : Type s} (H : Finset Z) (D : Z → Finset (Token (V := W) p))
variable {η : ℝ}
  (F : ∀ i j, List (Matrix (V := V) p i j)) (ks : ∀ i, List (ZMod (p i)))
  (xs : ∀ i, List (V i))
  (listed : ∀ i j L, L ∈ F i j ↔ L ∈ bin p S i j)
  (allk : ∀ i x, x ∈ ks i) (allx : ∀ i x, x ∈ xs i)

def answer (r d : ℕ) (i j : I) :=
  scan (ks i) (F i j) r (cutoff (p i) d)

def settled (r T d : ℕ) (η : ℝ) (i j : I) :=
  Correct (F i j) r (cutoff (p i) d) (answer p F ks r d i j) ∧
    Charged H (fun z => bin p (D z) i j) (xs j) (F i j) T d r η (answer p F ks r d i j)

include listed allk allx
omit [Fintype I] [DecidableEq I] in
theorem searched {k : ℕ} (h : Fits T d r η) (q : b ≤ T)
    (length : k ≤ batches T) (old : H.card ≤ fan T b r^k)
    (small : S.card ≤ 2^matrixBits T)
    (primes : ∀ i, p i ≤ 2^T) (inputs : ∀ j, Fintype.card (W j) ≤ 2^d) :
    ∀ i j, settled p H D F ks xs r T d η i j := by
  intro i j
  refine numbered (A := F i j) H (fun z => bin p (D z) i j) h (primes i)
    (old_bound H h.types q h.few length old) ?_ (inputs j) (allk i) (allx j)
  refine (card_le_card ?_).trans ((bin_size p S i j).trans small)
  intro L v
  letI : DecidableEq (Matrix (V := V) p i j) := Interpolate.homEq
  exact (listed i j L).mp (List.mem_toFinset.mp v)

end QIso.Assembly

