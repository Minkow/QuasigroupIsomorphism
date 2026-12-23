import Quasigroup.FibreWindowLocal

/-! Enumerate the alphabet by the individual row quotients, then the short words. Repeated symbols or different encodings of the same functional are harmless. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreWindow
open Gluing Equiv Finset
universe u
open Module Geometry.Prefix
variable {I J : Type u}
    {p : ℕ} [Fact p.Prime] {E : I → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module (ZMod p) (E i)]
    {D : J → Type u} [∀ j, AddCommGroup (D j)] [∀ j, Module (ZMod p) (D j)]
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000

variable [Fintype I] [∀ i, Finite (E i)] [DecidableEq I]

variable [Fintype J] [∀ j, Finite (D j)]
    (T : Space E →ₗ[ZMod p] Space D) (d : ℕ) (R : Finset I)

def alphabet (p : ℕ) [Fact p.Prime] (D : J → Type u) [∀ j, AddCommGroup (D j)]
    [∀ j, Module (ZMod p) (D j)] [∀ j, Finite (D j)] :
    Fintype (Entry (ZMod p) D) := by
  letI : ∀ j, Fintype (D j) := fun j => Fintype.ofFinite _
  exact Fintype.ofEquiv (Σ j, D j) (Equiv.sigmaCongrRight fun j =>
    (dualEquiv (ZMod p) (D j)).toEquiv)

def pool (p : ℕ) [Fact p.Prime] (D : J → Type u) [∀ j, AddCommGroup (D j)]
    [∀ j, Module (ZMod p) (D j)] [∀ j, Finite (D j)] (d : ℕ) : Finset (Dual (ZMod p) (Space D)) := by
  letI := alphabet p D
  exact (short (Entry (ZMod p) D) (8*(1+d))).image assemble

def search := (pool p D d).filter fun l => supportTest R (T.dualMap l) = true

theorem search_iff (l : Dual (ZMod p) (Space D)) :
    l ∈ search T d R ↔ l ∈ listed T d R := by
  letI := alphabet p D
  rw [search,mem_filter,supported]
  refine and_congr_left' ?_
  constructor
  · intro h
    obtain ⟨X,a,rfl⟩ := mem_image.mp h
    exact ⟨X.image Sigma.fst,card_image_le.trans ((short_spec _ _ _).mp a),sum_based X⟩
  intro h
  obtain ⟨X,a,rfl⟩ := encode_sparse (show l ∈ sparse (ZMod p) D (8*(1+d)) from h)
  exact mem_image.mpr ⟨X,(short_spec _ _ _).mpr a,rfl⟩

theorem equal (l f : Dual (ZMod p) (Space E)) :
    supportTest ∅ (l-f) = true ↔ l = f := by
  rw [supported,← sub_eq_zero]
  constructor
  · intro h
    exact LinearMap.ext fun x => h x (by simp)
  intro e
  rw [e]
  exact fun _ _ => rfl

end QIso.FibreWindow

