import Quasigroup.AssemblyPrune

/-! Charge all children of each live prefix, even if none of them will extend. Different prefixes can have different and spurious target lists. -/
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

def children (S : Finset (Token (V := V) p)) (n : I → I → ℕ) (g : ℕ) :=
  H.sigma (fun z => menu p S (D z) n g)

def fan (T b r : ℕ) := ((2^matrixBits T)^r)^(4*b^2)

omit [∀ i, Fintype (V i)] in
theorem next_bound {k : ℕ} (size : Fintype.card I ≤ 2*b) (m : ∀ i j, n i j ≤ r)
    (small : S.card ≤ 2^matrixBits T) (old : H.card ≤ fan T b r^k) :
    (children p H D S n g).card ≤ fan T b r^(k+1) := by
  rw [children,card_sigma,pow_succ]
  calc
    _ ≤ ∑ _ ∈ H, fan T b r :=
      sum_le_sum fun _ _ => menu_count p size m small
    _ = H.card*fan T b r := by rw [sum_const,smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ old

omit [∀ i, Fintype (V i)] in
theorem live (b : ∀ i, V i ≃+ W i) (ok : Ready p S r g B)
    {z : Z} (hz : z ∈ H) (e : D z = switched p b S) :
    ∃ q ∈ children p H D S n g, q.1 = z ∧ q.2 = moved p b B := by
  obtain ⟨C,u,v⟩ := survives p b ok e
  exact ⟨⟨z,C⟩,mem_sigma.mpr ⟨hz,u⟩,rfl,v⟩

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (V i)] in
theorem old_bound {k : ℕ} (t : 2 ≤ T) (q : b ≤ T) (m : r ≤ 2*T)
    (length : k ≤ batches T) (old : H.card ≤ fan T b r^k) :
    H.card ≤ 2^prefixBits T :=
  old.trans ((Nat.pow_le_pow_right (by unfold fan; positivity) length).trans
    (combinations t q m le_rfl))

end QIso.Assembly

