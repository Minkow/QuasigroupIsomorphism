import Quasigroup.ShearFilter

/-! Apply the block polynomial to the representation of a single
element. The transfer law concerns an additive map which may only
intertwine on one cyclic submodule. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BlockTest
open Gluing.Patch
universe u v w i
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
  {W : Type w} [AddCommGroup W] [DistribMulAction G W]
  {s t : G} {a b : Shape} {x : V}

abbrev project (a : Shape) (s : G) (V : Type*) [AddCommGroup V]
    [DistribMulAction G V] : AddMonoid.End V := a.keep (linear V s)

theorem power_linear (s : G) (x : V) (n : ℕ) :
    (linear V s ^ n) x = s^n • x := by
  induction n with
  | zero => rw [pow_zero,pow_zero,one_smul]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_smul,← ih]
    rfl

theorem pass (a : Shape) (f : V →+ W) (e : ∀ n : ℕ, f (s^n • x) = s^n • f x) :
    f (project a s V x) = project a s W (f x) := by
  let l : AddMonoid.End V →+ W := f.comp (AddMonoidHom.eval x)
  let r : AddMonoid.End W →+ W := AddMonoidHom.eval (f x)
  apply a.keep_equal (x := linear V s) (y := linear W s) l r
  intro n
  change f ((linear V s ^ n) x) = (linear W s ^ n) (f x)
  rw [power_linear,power_linear,e]

theorem act_fixed (e : s • x = x) (n : ℕ) : s^n • x = x := by
  induction n with
  | zero => rw [pow_zero,one_smul]
  | succ n ih => rw [pow_succ,mul_smul,e,ih]

theorem drop (a : Shape) (e : s • x = x) : project a s V x = 0 := by
  let l : AddMonoid.End V →+ V := AddMonoidHom.eval x
  have same (n : ℕ) : l (linear V s ^ n) = l ((1 : AddMonoid.End V)^n) := by
    rw [one_pow]
    exact (power_linear s x n).trans (act_fixed e n)
  have h := a.keep_equal _ _ same
  rw [a.keep_one,map_zero] at h
  exact h

theorem unchanged (b : Shape) (comm : Commute s t) (e : s • x = x) :
    s • project b t V x = project b t V x := by
  have h (n : ℕ) : linear V s (t^n • x) = t^n • linear V s x := by
    change s • (t^n • x) = t^n • s • x
    rw [←mul_smul,(comm.pow_right n).eq,mul_smul]
  change linear V s _ = _
  rw [pass b (linear V s) h,show linear V s x = x from e]

theorem both_drop (a b : Shape) (comm : Commute s t) (e : s • x = x) :
    project a s V (project b t V x) = 0 := drop a (unchanged b comm e)

end QIso.BlockTest
