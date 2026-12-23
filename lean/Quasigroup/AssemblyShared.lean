import Quasigroup.AssemblyBins
import Quasigroup.AssemblySheet

/-! A single successful batch controls every included shape, using its own slot assignment even when the assignment has repetitions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Assembly
open Finset Fourier Shifts Cluster
universe u v w s t i j l
variable {I : Type v} {V : I → Type w} [∀ i, AddCommGroup (V i)]
  (p : I → ℕ) [∀ i, Fact (Nat.Prime (p i))]
variable [∀ i, Module (ZMod (p i)) (V i)]
  {J : Type s} [Fintype J] [DecidableEq J] (k : J → I)
  {A : Type u} [AddCommGroup A] (e : A ≃+ (∀ j, V (k j)))
  (M : ∀ j, Finset (A →+ (V (k j) →+ ZMod (p (k j)))))
variable {S : Finset (Token (V := V) p)} {n : I → I → ℕ} {g r T : ℕ}
  {B : ∀ i j, Fin (n i j) → Matrix (V := V) p i j}
  (ok : Ready p S r g B) (sub : sheet (V := V) p k e M ⊆ S)

def restrict (B : ∀ i j, Fin (n i j) → Matrix (V := V) p i j) :=
  fun i j => B (k i) (k j)

include ok in
omit [Fintype J] [DecidableEq J] [∀ i, Module (ZMod (p i)) (V i)] in
theorem strong_shared :
    StrongBlocks (fun j => p (k j)) (restrict p k B) g :=
  fun i j => (ok (k i) (k j)).2.2.1

include ok sub in
theorem spans_shared : Spans e (fun j => p (k j)) M (restrict p k B) := by
  intro F m i j
  exact (ok (k i) (k j)).2.2.2 _ ((in_bin p).mpr
    (sub ((in_bin p).mp (in_sheet p k e M m i j))))

open Predictor
include ok sub in
theorem shared [Fintype A] [∀ i, Fintype (V i)] (size : Fintype.card J ≤ T)
    (base : ∀ i, p i ≤ 2^T) :
    let D := group e (fun j => p (k j)) M
    Fintype.card D ≤ 2^(T^3*r) ∧ transposeClosed D ∧ IsLarge D (radius g) ∧
      Sparse.IndependentBlocks M D (P e (fun j => p (k j))) := by
  have a := spans_shared p k e M ok sub
  exact ⟨order e _ _ _ a size (fun j => base (k j))
      (fun i j => (ok (k i) (k j)).1.le),
    closed e _ _,large e _ _ _ a (strong_shared p k ok),independent e _ _⟩

end QIso.Assembly

