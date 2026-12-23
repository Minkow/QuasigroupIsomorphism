import Quasigroup.DigitRead
import Quasigroup.QuadCompress

/-! The value of a dictionary on observed points only depends on the partition into fibers. Replace the full dual group by any short spanning list. -/
set_option autoImplicit false
namespace QIso.Fourier.Predictor
open Finset
universe u v w t
variable {G : Type u} [Fintype G] {A : Type v} [DecidableEq A]
  (π : G → A) (u : G → Bool) (a : A)
variable {C : Type w} [Fintype C] {Y : Type t}
  (e : Y ↪ (C → Bool)) (f : G → Y) (L : List Y)

variable {B : Type*} [DecidableEq B] (σ : G → B)

theorem count_same (v : ∀ x y, π x = π y ↔ σ x = σ y) (x : G) :
    countAt π u (π x) = countAt σ u (σ x) := by
  have h : (univ.filter (fun y => π y = π x)) = univ.filter (fun y => σ y = σ x) := by
    ext y
    simp [v]
  simp only [countAt,h]

variable [AddCommGroup G]

theorem same (all : ∀ y, y ∈ L) (v : ∀ x y, π x = π y ↔ σ x = σ y) (x : G) :
    read π e f L (π x) = dictionary e f σ (σ x) := by
  rw [← read_eq _ _ _ _ _ all]
  unfold read
  congr 1
  funext c
  exact count_same _ _ σ v x

open scoped Classical
variable {n k : ℕ} [NeZero n] {M : AddSubgroup (Form G)} {Γ : Set (Pair n G)}
  (m : Γ ⊆ valid n M) (safe : Clean Γ (slots M))

theorem reduce (all : ∀ y, y ∈ L) (a : Fin k → Option Γ)
    (v : span a = AddSubgroup.closure Γ) (x : G) :
    read (values a) e f L (values a x) =
      dictionary e f (generate m safe).readout ((generate m safe).readout x) :=
  same (values a) e f L _ all (partition m safe a v) x

end QIso.Fourier.Predictor

