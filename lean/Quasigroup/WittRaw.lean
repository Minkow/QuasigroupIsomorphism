import Quasigroup.WittPick

/-! Finite predicates on field and form tables. In particular the symmetry test takes a function on field elements, not an automorphism supplied by a recognition procedure. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Polar
open Module Parabolic Sesqui
universe v
variable {K X : Type v} [Field K] [AddCommGroup X] [Module K X]


structure Raw (K X : Type v) where
  σ : K → K
  η : K
  B : X → X → K
  q : X → K
  marked : Bool

namespace Raw
variable (w : Raw K X)

structure Valid : Prop where
  plus : ∀ x y, w.σ (x + y) = w.σ x + w.σ y
  times : ∀ x y, w.σ (x * y) = w.σ x * w.σ y
  invol : ∀ x, w.σ (w.σ x) = x
  norm : w.η * w.σ w.η = 1
  add : ∀ x y z, w.B x (y+z) = w.B x y + w.B x z
  scale : ∀ (a : K) x y, w.B x (a • y) = a * w.B x y
  swap : ∀ x y, w.B y x = -w.η * w.σ (w.B x y)
  reg : ∀ x, (∀ y, w.B x y = 0) → x = 0
  plain : w.marked = false → w.q = 0 ∧
    ∀ x, ∃ t, w.B x x + t - w.η * w.σ t = 0
  extra : w.marked = true → (∀ t, t + w.η * w.σ t = 0) ∧
    (∀ (a : K) x, w.q (a • x) = a*a*w.q x) ∧
    ∀ x y, w.q (x + y) = w.q x + w.q y + w.B x y

def automorphism (h : w.Valid) : K ≃+* K where
  toFun := w.σ
  invFun := w.σ
  left_inv := h.invol
  right_inv := h.invol
  map_mul' := h.times
  map_add' := h.plus

def assemble (h : w.Valid) : Model K X where
  s := ⟨w.automorphism h,h.invol,w.η,h.norm⟩
  B := ⟨w.automorphism h,-w.η,w.B,h.add,h.scale,h.swap,h.reg⟩
  q := w.q
  marked := w.marked
  twist := rfl
  sign := rfl
  plain := h.plain
  extra := h.extra

def check : Option (Model K X) :=
  if h : w.Valid then some (w.assemble h) else none

def ofModel (O : Model K X) : Raw K X := ⟨O.s.σ,O.s.η,O.B.val,O.q,O.marked⟩

theorem valid (O : Model K X) : (ofModel O).Valid := by
  refine ⟨map_add O.s.σ,map_mul O.s.σ,O.s.invol,O.s.norm,O.B.add,O.B.scale,?_,
    O.B.reg,O.plain,O.extra⟩
  intro x y
  change O.B y x = -O.s.η * O.s.σ (O.B x y)
  rw [O.B.swap,O.sign,O.twist]

theorem original (O : Model K X) : (ofModel O).check = some O := by
  rw [check,dif_pos (valid O)]
  rcases O with ⟨⟨σ,i,η,n⟩,⟨τ,ε,B,a,b,c,d⟩,q,m,t,s,g,h⟩
  dsimp only at t s
  subst τ
  subst ε
  congr 1
  simp only [assemble,ofModel,automorphism]
  congr 3 <;> ext <;> rfl

end Raw

end QIso.Polar

