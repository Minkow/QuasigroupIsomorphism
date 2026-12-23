import Quasigroup.OrthogonalPart
import Quasigroup.ParaQuadratic

/-! A plane normalized by B(v,u)=1. The correction of v uses the quadratic value itself when a refinement is present. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Polar
open Module Parabolic Sesqui
universe v
variable {K X : Type v} [Field K] [AddCommGroup X] [Module K X]


/-- A marked refinement is retained on every perpendicular complement, even
when its restriction is zero. The second coordinate of the form is linear. -/
structure Model (K X : Type v) [Field K] [AddCommGroup X] [Module K X] where
  s : Shape K
  B : Form K X
  q : X → K
  marked : Bool
  twist : B.σ = s.σ
  sign : B.ε = -s.η
  plain : marked = false → q = 0 ∧ ∀ x, ∃ t : K, B x x + t - s.star t = 0
  extra : marked = true → s.Skew ∧ (∀ a : K, ∀ x : X, q (a • x) = a*a*q x) ∧
    ∀ x y, q (x + y) = q x + q y + B x y

variable (O : Model K X)

def Room (n : ℕ) := ∃ L : Submodule K X, n ≤ finrank K L ∧
  (∀ x ∈ L, ∀ y ∈ L, O.B x y = 0) ∧ ∀ x ∈ L, O.q x = 0

structure Pair where
  u : X
  v : X
  uu : O.B u u = 0
  vv : O.B v v = 0
  vu : O.B v u = 1
  qu : O.q u = 0
  qv : O.q v = 0

theorem Model.swap (x y : X) : O.B y x = - O.s.star (O.B x y) := by
  rw [O.B.swap,O.sign,O.twist,neg_mul]
  rfl

theorem Model.self (t : O.marked = true) (x : X) : O.B x x = 2*O.q x := by
  obtain ⟨_,a,b⟩ := O.extra t
  have h := a (1+1) x
  rw [add_smul,one_smul,b] at h
  calc
    _ = (O.q x + O.q x + O.B x x) - (O.q x + O.q x) := by ring
    _ = _ := by rw [h]; ring

theorem Model.unit {u : X} (h : u ≠ 0) : ∃ v : X, O.B v u = 1 := by
  obtain ⟨v,n⟩ : ∃ v, O.B v u ≠ 0 :=
    not_forall.mp (fun a => h (O.B.right_reg _ a))
  refine ⟨O.s.σ (O.B v u)⁻¹ • v,?_⟩
  rw [O.B.scale_left,O.twist,O.s.invol,inv_mul_cancel₀ n]

theorem Model.adjust {u v : X} (z : O.B u u = 0) (a : O.q u = 0)
    (b : O.B v u = 1) :
    ∃ t : K, O.B (v+t•u) u = 1 ∧ O.B (v+t•u) (v+t•u) = 0 ∧
      O.q (v+t•u) = 0 := by
  have ok (t : K) : O.B (v+t•u) u = 1 := by
    rw [O.B.add_left,O.B.scale_left,z,mul_zero,add_zero,b]
  cases m : O.marked with
  | false =>
    obtain ⟨q,d⟩ := O.plain m
    obtain ⟨t,e⟩ := d v
    refine ⟨t,ok t,?_,by rw [q]; rfl⟩
    rw [O.B.add,O.B.scale,ok,mul_one,O.B.add_left,O.swap v (t•u),O.B.scale,b,mul_one]
    convert e using 1
    ring
  | true =>
    obtain ⟨_,r,s⟩ := O.extra m
    have l : O.q (v + (-O.q v) • u) = 0 := by
      rw [s,r,a,O.B.scale,b]
      ring
    exact ⟨_,ok _,by rw [O.self m,l,mul_zero],l⟩

theorem Room.pair [FiniteDimensional K X] {O : Model K X} {n : ℕ} (r : Room O (n+1)) : Nonempty (Pair O) := by
  obtain ⟨L,b,p,q⟩ := r
  letI := Module.finrank_pos_iff.mp (show 0 < finrank K L by omega)
  obtain ⟨u,h⟩ := exists_ne (0 : L)
  have a : u.val ≠ 0 := fun k => h (Subtype.ext k)
  obtain ⟨v,c⟩ := O.unit a
  obtain ⟨t,e,f,g⟩ := O.adjust (p u u.property u u.property) (q u u.property) c
  exact ⟨⟨u,_,p u u.property u u.property,f,e,q u u.property,g⟩⟩

end QIso.Polar

