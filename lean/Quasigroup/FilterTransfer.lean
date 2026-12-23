import Quasigroup.OrientationFilter

/-! Transfer the two block filters along a scalar character.
The map D need not be additive. No commutation between S and T
is needed for this direction. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BlockTest
universe u v w i
variable {X : Type u} [AddCommGroup X] {V : Type v} [AddCommGroup V]
    {k : Type w} [AddCommGroup k]
    {a b : Shape} {A B : AddMonoid.End X} {S T : AddMonoid.End V}
    {D : X → V} {f : V →+ k}

theorem follows (eq : ∀ x, D (A x) = S (D x)) (x : X) (n : ℕ) :
    D ((A^n) x) = (S^n) (D x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ']
    change D (A ((A^n) x)) = S ((S^n) (D x))
    rw [eq,ih]

theorem one_filter (eq : ∀ x, D (A x) = S (D x)) (ann : a.forward A = 0)
    (h : ∀ x y, f (D (x+y)) = f (D x)+f (D y)) (x : X) :
    f (a.keep S (D x)) = f (D x) := by
  let χ : X →+ k := AddMonoidHom.mk' (fun z => f (D z)) h
  let l : AddMonoid.End X →+ k := χ.comp (AddMonoidHom.eval x)
  let r : AddMonoid.End V →+ k := f.comp (AddMonoidHom.eval (D x))
  have same (n : ℕ) : l (A^n) = r (S^n) := congrArg f (follows eq x n)
  have e := a.keep_equal l r same
  rw [a.keep_forward ann] at e
  exact e.symm

theorem two_filters (i : ∀ x, D (A x) = S (D x)) (j : ∀ x, D (B x) = T (D x))
    (left : a.forward A = 0) (right : b.forward B = 0)
    (h : ∀ x y, f (D (x+y)) = f (D x)+f (D y)) (x : X) :
    f (a.keep S (b.keep T (D x))) = f (D x) := by
  have h' : ∀ x y, f.comp (a.keep S : AddMonoid.End V) (D (x+y)) =
      f.comp (a.keep S : AddMonoid.End V) (D x) + f.comp (a.keep S : AddMonoid.End V) (D y) := by
    intro u v
    simp only [AddMonoidHom.comp_apply,one_filter i left h,h]
  exact (one_filter j right h' x).trans (one_filter i left h x)

end QIso.BlockTest
