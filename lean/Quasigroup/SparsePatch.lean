import Quasigroup.SparseUnion
import Quasigroup.ScoreDirections

/-! Covering the dual by independent components. Simultaneous realizability of the named blocks must be proved when the ambient family is constructed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sparse
open Energy Finset Fourier
universe u v w t s
variable {A : Type u} [AddCommGroup A] [Fintype A]
  {J : Type t} [Fintype J] {Y : J → Type w}
  [∀ i, AddCommGroup (Y i)] [∀ i, Fintype (Y i)]
  (R : A → Finset (Dual A)) (π : ∀ i, Dual A → Y i)
  (M : ∀ i, Finset (A →+ Y i)) (τ : ℝ) (D : AddSubgroup (Form A))

def Separates := ∀ x y, (∀ i, π i x = π i y) → x = y
def Assembles := ∀ L : (i : J) → A →+ Y i, (∀ i, L i ∈ M i) →
  ∃ B ∈ D, ∀ i x, π i (B x) = L i x

def missing (i : J) := missed (projected R π i) (M i) τ

omit [Fintype J] in
theorem patch (h : Separates π) (p : Assembles π M D) :
    Score.Covered D (any (missing R π M τ)) R := by
  intro x e ξ a
  have w (i : J) : ∃ L ∈ M i, L x = π i ξ := by
    have r : covered (projected R π i) (M i) τ x := by
      by_contra z
      exact e ⟨i,z⟩
    obtain ⟨L,b,c⟩ := r _ (mem_image_of_mem _ a)
    exact ⟨L,(mem_filter.mp b).1,c⟩
  choose L g j using w
  obtain ⟨B,v,k⟩ := p L g
  exact ⟨B,v,h _ _ (fun i => (k i x).trans (j i))⟩

variable {K : J → Type s} [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, Module (K i) (Y i)]
  {I : Type v} [Fintype I] [DecidableEq I]
  (S : ∀ i, Scale (A × Y i)) {γ : ℝ}

def Routed :=
  ∀ i, Conditions (K := K i) (I := I) (S i) (projected R π i) (M i) τ γ

variable (d : Routed (K := K) (I := I) R π M τ S (γ := γ))

include d in
theorem bad_bound (c : ∀ i, clean (projected R π i) (M i) τ) :
    density (any (missing R π M τ)) ≤ Fintype.card J * γ :=
  price _ fun i => (uncovered _ _ _ _ (d i) (c i)).le

end QIso.Sparse

