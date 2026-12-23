import Quasigroup.SparsePatch

/-! Choose one supported lift for each component, then add them. This supplies the compatibility condition needed to assemble a whole directional frequency. -/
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

variable (P : ∀ i, Dual A →+ Y i)
def IndependentBlocks :=
  ∀ i, ∀ L ∈ M i, ∃ B ∈ D, (∀ x, P i (B x) = L x) ∧
    ∀ j, j ≠ i → ∀ x, P j (B x) = 0

omit [Fintype A] [∀ i, Fintype (Y i)] in
theorem blocks (h : IndependentBlocks M D P) :
    Assembles (fun i => P i) M D := by
  intro L e
  choose B u a b using fun i => h i _ (e i)
  refine ⟨∑ i, B i,D.sum_mem fun i _ => u i,?_⟩
  intro i x
  have t : (∑ j, B j) x = ∑ j, (B j) x := by
    let ev : Form A →+ Dual A := AddMonoidHom.mk' (fun F => F x) (fun _ _ => rfl)
    exact map_sum ev B univ
  change P i ((∑ j, B j) x) = _
  rw [t,map_sum,Fintype.sum_eq_single i (fun j r => b j i (Ne.symm r) x)]
  exact a i x

end QIso.Sparse

