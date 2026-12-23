import Quasigroup.AssemblyShared

/-! Count block occurrences before deduplication. The margin pays for the extra projection to individual slots and includes zero maps. -/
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

theorem projected_shapes (t : 2 ≤ T) :
    (2*T+1)^(T+3)*T ≤ 2^((2*T)^5) := by
  have u : 0 < T := by omega
  have v : T ≤ T^2 := Nat.le_self_pow (by decide) _
  have w := Nat.pow_le_pow_right u (by decide : 2 ≤ 5)
  have l : (2*T+1)*(T+3)+T ≤ (2*T)^5 := by
    rw [mul_pow,show (2*T+1)*(T+3)=2*T^2+7*T+3 by ring]
    omega
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) l)
  rw [pow_add (2:ℕ),pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) Nat.lt_two_pow_self.le

variable {Z : Type s} [Fintype Z]
  (sheets : Z → Finset (Token (V := V) p))

def batch := univ.biUnion sheets

theorem batch_count (t : 2 ≤ T) (z : Fintype.card Z ≤ (2*T+1)^(T+3))
    (h : ∀ x, (sheets x).card ≤ T*(2*T^2)*(2^T)^Cluster.Paper.width T) :
    2+(batch p sheets).card ≤ 2^matrixBits T := by
  refine le_trans (Nat.add_le_add_left ?_ 2) (blocks_small t le_rfl)
  have a : (batch p sheets).card ≤
      Fintype.card Z * (T*(2*T^2)*(2^T)^Cluster.Paper.width T) := by
    rw [← card_univ]
    exact card_biUnion_le_card_mul _ _ _ fun x _ => h x
  rw [← mul_assoc,← mul_assoc] at a
  exact a.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    ((Nat.mul_le_mul_right _ z).trans (projected_shapes t))))

theorem batch_move {W : I → Type t} [∀ i, AddCommGroup (W i)] (b : ∀ i, V i ≃+ W i)
    (other : Z → Finset (Token (V := W) p))
    (e : ∀ z, other z = (sheets z).image (switch p b)) :
    batch p other = (batch p sheets).image (switch p b) := by
  rw [batch,batch,biUnion_image]
  exact biUnion_congr rfl fun z _ => e z

end QIso.Assembly

