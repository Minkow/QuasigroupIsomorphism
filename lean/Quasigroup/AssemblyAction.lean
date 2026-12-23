import Quasigroup.AssemblyKernel

/-! Characters and forms under a genuine change of variables. The compatibility equation allows the same type to occur at several distinct positions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Assembly
open Finset Fourier Shifts
universe u v w s t i j
variable {A : Type u} [AddCommGroup A] {I : Type v} [Fintype I] [DecidableEq I]
  {V : I → Type w} [∀ i, AddCommGroup (V i)]
  (e : A ≃+ (∀ i, V i))
variable (p : I → ℕ) [∀ i, Fact (Nat.Prime (p i))] [∀ i, Module (ZMod (p i)) (V i)]
open Cluster
variable {U : Type s} [AddCommGroup U] {W : I → Type t}
  [∀ i, AddCommGroup (W i)] [∀ i, Module (ZMod (p i)) (W i)]
  (f : U ≃+ (∀ i, W i))
  (a : A ≃+ U) (b : ∀ i, V i ≃+ W i)

def dual (a : A ≃+ U) : Dual A ≃+ Dual U where
  toFun χ := χ.compAddMonoidHom a.symm.toAddMonoidHom
  invFun ψ := ψ.compAddMonoidHom a.toAddMonoidHom
  left_inv χ := by ext x; simp
  right_inv ψ := by ext x; simp
  map_add' χ ψ := by ext u; rfl

theorem dual_at (χ : Dual A) (x : A) : dual a χ (a x) = χ x := by
  change χ (a.symm (a x)) = _
  rw [AddEquiv.symm_apply_apply]

def castForm := act a (dual a)

theorem cast_at (F : Form A) (x y : A) : castForm a F (a x) (a y) = F x y := by
  rw [castForm,Cluster.square,dual_at]

theorem cast_flip (F : Form A) : castForm a (transpose F) = transpose (castForm a F) := by
  ext x y
  obtain ⟨u,rfl⟩ := a.surjective x
  obtain ⟨v,rfl⟩ := a.surjective y
  rw [cast_at,transpose_apply,transpose_apply,cast_at]

def Aligned := ∀ i x, get f i (a x) = b i (get e i x)

omit [Fintype I] [∀ i, Module (ZMod (p i)) (V i)] [∀ i, Module (ZMod (p i)) (W i)] in
theorem put_at (h : Aligned e f a b) (i : I) (x : V i) :
    a (put e i x) = put f i (b i x) := by
  apply f.injective
  funext j
  change get f j (a (put e i x)) = get f j (put f i (b i x))
  rw [h]
  by_cases z : j = i
  · subst j; rw [same,same]
  rw [other _ z,other _ z,map_zero]

end QIso.Assembly

