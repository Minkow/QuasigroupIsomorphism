import Quasigroup.AssemblyBins

/-! The target lists are available before any choice of bases. Every genuine transport occurs in their Cartesian product. -/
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

variable {W : I → Type t} [∀ i, AddCommGroup (W i)] (b : ∀ i, V i ≃+ W i)

theorem ready_move (ok : Ready p S r g B) :
    Ready p (S.image (switch p b)) r g (moved p b B) := by
  intro i j
  obtain ⟨z,m,q,u⟩ := ok i j
  have v := bin_move p b S i j
  refine ⟨z,fun k => (v _).mp (m k),strong_move _ _ q,?_⟩
  intro Y h
  obtain ⟨X,rfl⟩ := (act (b j) (out p b i)).surjective Y
  obtain ⟨c,rfl⟩ := u X ((v _).mpr h)
  exact ⟨c,combo_move _ _ _ _⟩

variable [Fintype I] [DecidableEq I] [∀ i, Fintype (V i)]

def options (S : Finset (Token (V := V) p)) (n : I → I → ℕ) (g : ℕ) :=
  Fintype.piFinset (fun i => Fintype.piFinset (fun j =>
    bases (ZMod (p i)) ((p i)^g-1) (bin p S i j) (n i j)))

theorem test (small : ∀ i j, n i j < r) :
    B ∈ options p S n g ↔ Ready p S r g B := by
  simp only [options,Fintype.mem_piFinset]
  exact ⟨from_target p small,in_target p⟩

theorem offered (ok : Ready p S r g B) : B ∈ options p S n g :=
  (test p (fun i j => (ok i j).1)).mpr ok

end QIso.Assembly

