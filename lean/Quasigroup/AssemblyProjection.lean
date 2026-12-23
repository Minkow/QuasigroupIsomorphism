import Quasigroup.AssemblyAxes

/-! Read one output character on one slot and express it in the prime field of that slot. Distinct slots need not have the same scalar field. -/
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

abbrev Output (i : I) := V i →+ ZMod (p i)

def P (i : I) : Dual A →+ (V i →+ ZMod (p i)) :=
  AddMonoidHom.mk' (fun χ => row (p i) (χ.compAddMonoidHom (put e i))) (by
    intro χ ψ
    ext x
    dsimp only [AddMonoidHom.add_apply]
    apply primitive_inj
    rw [eval_row,AddChar.compAddMonoidHom_apply,AddChar.add_apply,AddChar.map_add_eq_mul,
      eval_row,eval_row,AddChar.compAddMonoidHom_apply,AddChar.compAddMonoidHom_apply])

omit [Fintype I] in
theorem P_eval (i : I) (χ : Dual A) (x : V i) :
    primitive (p i) (P e p i χ x) = χ (put e i x) :=
  eval_row (χ.compAddMonoidHom (put e i)) x

theorem separates : Sparse.Separates (fun i => P e p i) := by
  intro χ ψ h
  apply dual_ext e
  intro i x
  rw [← P_eval e p i,← P_eval e p i]
  exact congrArg _ (DFunLike.congr_fun (h i) x)

def lift (i : I) (L : A →+ (V i →+ ZMod (p i))) : Form A :=
  AddMonoidHom.mk' (fun h => (primitive (p i)).compAddMonoidHom ((L h).comp (get e i))) (by
    intro x y
    ext z
    dsimp only [AddChar.compAddMonoidHom_apply,AddMonoidHom.comp_apply,AddChar.add_apply]
    rw [map_add,AddMonoidHom.add_apply,AddChar.map_add_eq_mul])

end QIso.Assembly

