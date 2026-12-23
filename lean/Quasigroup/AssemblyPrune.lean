import Quasigroup.AssemblyOptionCount
import Quasigroup.AssemblyTotal
import Quasigroup.AssemblyRelabel

/-! Reject unequal block counts before forming the target product. This gives a source-only bound for every target, including false candidates. -/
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
def switched {W : I → Type t} [∀ i, AddCommGroup (W i)] (b : ∀ i, V i ≃+ W i)
    (S : Finset (Token (V := V) p)) := S.image (switch p b)

variable [Fintype I] [DecidableEq I] [∀ i, Fintype (V i)]
variable {W : I → Type t} [∀ i, AddCommGroup (W i)] [∀ i, Fintype (W i)]
  {U : Finset (Token (V := W) p)}

def menu (S : Finset (Token (V := V) p)) (U : Finset (Token (V := W) p))
    (n : I → I → ℕ) (g : ℕ) :=
  if ∀ i j, (bin p U i j).card = (bin p S i j).card then options p U n g else ∅

omit [∀ i, Fintype (V i)] in
theorem menu_count (size : Fintype.card I ≤ 2*b) (m : ∀ i j, n i j ≤ r)
    (small : S.card ≤ 2^matrixBits T) :
    (menu p S U n g).card ≤ ((2^matrixBits T)^r)^(4*b^2) := by
  rw [menu]
  split
  · rename_i h
    apply option_bound p size m
    exact fun i j => (h i j).le.trans ((bin_size p S i j).trans small)
  exact Nat.zero_le _

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] in
theorem same_size (b : ∀ i, V i ≃+ W i) (i j : I) :
    (bin p (switched p b S) i j).card = (bin p S i j).card := by
  have h := image_rule (act (b j) (out p b i)).toEquiv (bin_move p b S i j)
  rw [switched,h]
  exact card_image_of_injective _ (act (b j) (out p b i)).toEquiv.injective

omit [∀ i, Fintype (V i)] in
theorem survives (b : ∀ i, V i ≃+ W i) (ok : Ready p S r g B)
    (e : U = switched p b S) :
    ∃ C ∈ menu p S U n g, C = moved p b B := by
  subst U
  rw [menu,if_pos (same_size (S := S) p b)]
  exact ⟨_,offered p (ready_move p b ok),rfl⟩

end QIso.Assembly

