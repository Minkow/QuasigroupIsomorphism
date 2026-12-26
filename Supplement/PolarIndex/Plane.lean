import Supplement.QuadraticSmall
import Quasigroup.WittRecover

/-!
# A hyperbolic pair in dimension three

Use the marked anisotropic bound for quadratic forms. In the
unmarked case the third perpendicular vector has nonzero self-pairing
under the anisotropy assumption, which suffices for cancellation
over the fixed field of the involution.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarIndex
open Module Submodule Polar
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  [Finite K] [Finite V]

theorem null (O : Model K V) (d : 3 ≤ finrank K V) : ∃ x, x ≠ 0 ∧ O.N x = 0 := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  by_contra! a
  cases m : O.marked with
  | true =>
    have h : Quadratic.Anisotropic O := by
      intro x n
      simpa only [Model.N,m,if_true] using a x n
    have := Quadratic.small m h
    omega
  | false =>
    letI := finrank_pos_iff.mp (show 0 < finrank K V by omega)
    obtain ⟨x,nx⟩ := exists_ne (0 : V)
    obtain ⟨y,xy,b⟩ := Quadratic.perpendicular (O := O) d x
    have ny : y ≠ 0 := by simpa using b 0
    obtain ⟨z,nz,xz,yz⟩ := Quadratic.third (O := O) d x y
    obtain ⟨s,t,u,v,h⟩ := O.cancel z (a x nx) (a y ny)
    apply a _ _ ((O.join xy xz yz u v).trans h)
    intro e
    have f := congrArg (O.B z) e
    rw [O.B.add,O.B.add,O.B.scale,O.B.scale,O.B.flip_zero xz,O.B.flip_zero yz,
      mul_zero,mul_zero,add_zero,zero_add,O.B.zero_right] at f
    exact a z nz (by simp only [Model.N,m,Bool.false_eq_true,if_false]; exact f)

theorem pair (O : Model K V) (d : 3 ≤ finrank K V) : Nonempty (Pair O) := by
  obtain ⟨x,n,h⟩ := null O d
  obtain ⟨b,q⟩ := O.vanishes h
  obtain ⟨y,l⟩ := O.unit n
  obtain ⟨a,f,g,r⟩ := O.adjust b q l
  exact ⟨⟨x,_,b,g,f,q,r⟩⟩

theorem chart (O : Model K V) (n : ℕ) (d : 2*n+1 ≤ finrank K V) : Nonempty (Chart O n) := by
  induction n generalizing V with
  | zero => exact ⟨blank O⟩
  | succ n ih =>
    obtain ⟨P⟩ := pair O (by omega)
    rw [P.rank] at d
    obtain ⟨C⟩ := ih P.residual (by omega)
    exact ⟨Polar.step P C⟩

end QIso.Supplement.PolarIndex
