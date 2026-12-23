import Quasigroup.AssemblyTag
import Quasigroup.NumberCombined

/-! A certificate shared by both sides. It is obtained by the source search or by checking the proposed target bases. -/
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

def Ready (S : Finset (Token (V := V) p)) (r g : ℕ)
    (B : ∀ i j, Fin (n i j) → Matrix (V := V) p i j) : Prop :=
  ∀ i j, n i j < r ∧ (∀ k, B i j k ∈ bin p S i j) ∧
    Strong (ZMod (p i)) (B i j) ((p i)^g-1) ∧
    ∀ L ∈ bin p S i j, ∃ c, L = combo (ZMod (p i)) (B i j) c

variable [∀ i, Fintype (V i)]

theorem from_scan (F : ∀ i j, List (Matrix (V := V) p i j))
    (ks : ∀ i, List (ZMod (p i))) (eta : ∀ i x, x ∈ ks i)
    (listed : ∀ i j L, L ∈ F i j ↔ L ∈ bin p S i j)
    (success : ∀ i j, scan (ks i) (F i j) r ((p i)^g-1) = .basis (n i j) (B i j)) :
    Ready p S r g B := by
  intro i j
  have a := scan_ok (eta i) (F i j) r ((p i)^g-1)
  rw [success] at a
  obtain ⟨v,m,q,s⟩ := a
  exact ⟨v,fun k => (listed i j _).mp (m k),q,fun L h => s L ((listed i j _).mpr h)⟩

theorem from_target (size : ∀ i j, n i j < r)
    (ok : ∀ i j, B i j ∈ bases (ZMod (p i)) ((p i)^g-1) (bin p S i j) (n i j)) :
    Ready p S r g B :=
  fun i j => ⟨size i j,bases_iff.mp (ok i j)⟩

theorem in_target (ok : Ready p S r g B) :
    ∀ i j, B i j ∈ bases (ZMod (p i)) ((p i)^g-1) (bin p S i j) (n i j) :=
  fun i j => bases_iff.mpr (ok i j).2

end QIso.Assembly

