import Quasigroup.AssemblySearch

/-! The actual per-pair scans either give a charged point exit or extend the current lists while preserving the induction on the number of batches. -/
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

def Exit {X : Type u} {Y : Type w} {K : Type l} [AddCommGroup X] [AddCommGroup Y] :
    Reply X Y K → Prop
  | .low .. | .full .. => True
  | .basis .. => False

def Continued (S : Finset (Token (V := V) p)) (T b d r k : ℕ) :=
  ∃ (n : I → I → ℕ) (B : ∀ i j, Fin (n i j) → Matrix (V := V) p i j),
    (∀ i j, answer p F ks r d i j = .basis (n i j) (B i j)) ∧
    Ready p S r (rankCut d) B ∧
    (children p H D S n (rankCut d)).card ≤ fan T b r^(k+1) ∧
    ∀ (z : Z), z ∈ H → ∀ b : ∀ i, V i ≃+ W i, D z = switched p b S →
      ∃ q ∈ children p H D S n (rankCut d), q.1 = z ∧ q.2 = moved p b B

include listed allk allx in
theorem advance {k : ℕ} (h : Fits T d r η) (q : b ≤ T)
    (length : k < batches T) (old : H.card ≤ fan T b r^k)
    (small : S.card ≤ 2^matrixBits T) (size : Fintype.card I ≤ 2*b)
    (primes : ∀ i, p i ≤ 2^T) (inputs : ∀ j, Fintype.card (W j) ≤ 2^d) :
    (∃ i j, Exit (answer p F ks r d i j) ∧ settled p H D F ks xs r T d η i j) ∨
      Continued p H D F ks S T b d r k := by
  by_cases e : ∃ i j, Exit (answer p F ks r d i j)
  · obtain ⟨i,j,v⟩ := e
    exact Or.inl ⟨i,j,v,searched p H D F ks xs listed allk allx h q length.le
      old small primes inputs i j⟩
  have done (i j : I) : ∃ (n : ℕ) (B : Fin n → Matrix (V := V) p i j),
      answer p F ks r d i j = .basis n B := by
    cases y : answer p F ks r d i j with
    | basis n B => exact ⟨n,B,rfl⟩
    | low n B c => exact (e ⟨i,j,by rw [y]; trivial⟩).elim
    | full n B => exact (e ⟨i,j,by rw [y]; trivial⟩).elim
  choose n B good using done
  have v : Ready p S r (rankCut d) B := from_scan p F ks allk listed good
  exact Or.inr ⟨n,B,good,v,next_bound p H D size (fun i j => (v i j).1.le) small old,
    fun z hz b u => live p H D b v hz u⟩

end QIso.Assembly

