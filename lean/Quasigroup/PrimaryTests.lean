import Quasigroup.PrimaryAutomorphisms
import Quasigroup.PrimaryCompress
import Quasigroup.ScalarOrbitPolar

/-! Diagonal restrictions suffice for all polar equations, including nonsquarefree output moduli. The target is moved to the source once. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Primary
open Finset Glue
universe u v w
variable {n p m : ℕ} {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
variable (sq : Squarefree n) (kill : ∀ x : X, n • x = 0)

open Flatten ScalarOrbit Doubling.Test

variable (u : X ≃+ Y) (a : AddAut X)

def shift (M : Y →+ Y) : X →+ X :=
  u.symm.toAddMonoidHom.comp (M.comp u.toAddMonoidHom)

def lower (i : Key n) : Condition X Y → Doubling.Test (field i) (V i X)
  | .fail => .linear 0 0
  | .linear L M => .linear (restrict i L) (restrict i (shift u M))
  | @Condition.quad _ _ _ _ m h q r =>
    letI : NeZero m := ⟨h.ne'⟩
    .form (compress q.polar i) (compress (r.pull u.toAddMonoidHom).polar i)

include sq kill

theorem test_map (L : X →+ X) (M : Y →+ Y) :
    Coarse (a.trans u) (.linear L M) ↔
      ∀ i : Key n, valid (aut i a) (lower u i (.linear L M)) := by
  constructor
  · intro h i x
    apply Subtype.ext
    exact u.eq_symm_apply.mpr (h x.val)
  intro h x
  have e : a.toAddMonoidHom.comp L = (shift u M).comp a.toAddMonoidHom :=
    ext sq kill fun i y => congrArg Subtype.val (h i y)
  exact u.eq_symm_apply.mp (DFunLike.congr_fun e x)

theorem test_form (h : 0 < m) (q : Scalar X m) (r : Scalar Y m) :
    Coarse (a.trans u) (.quad h q r) ↔
      ∀ i : Key n, valid (aut i a) (lower u i (.quad h q r)) := by
  letI : NeZero m := ⟨h.ne'⟩
  let b := r.pull u.toAddMonoidHom
  let c := r.pull (a.trans u).toAddMonoidHom
  have e (i : Key n) (x y : V i X) :
      compress q.polar i x y = compress b.polar i (aut i a x) (aut i a y) ↔
        q.polar x.val y.val = c.polar x.val y.val := by
    rw [recover]
    unfold b c
    rw [Scalar.pulled,Scalar.pulled]
    rfl
  change (∀ x y, q.polar x y = r.polar (a.trans u x) (a.trans u y)) ↔ _
  constructor
  · intro d i x y
    apply (e i x y).mpr
    rw [d,show c.polar x.val y.val = _ from Scalar.pulled _ _ _ _]
    rfl
  intro d x y
  have eq : q.polar = c.polar := by
    apply ext sq kill
    intro i z
    apply ext sq kill
    intro j w
    by_cases t : i = j
    · subst j
      exact (e i z w).mp (d i z w)
    rw [mixed q.polar t,mixed c.polar t]
  rw [eq]
  exact Scalar.pulled _ _ _ _

end QIso.Primary

