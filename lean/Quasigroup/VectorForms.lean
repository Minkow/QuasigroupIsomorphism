import Quasigroup.OneLine

/-! Actual bilinear forms encoding prescribed vector images. The
indices separate the original forms, the line and the cross terms. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence.Vector
open Module LinearMap Pairing
universe u v w t
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {ι : Type w} {σ : Type t}

variable (J : Pairing k V) (A B : Forms k V ι) (v w : σ → V)

def horizontal (f : LinearMap.BilinForm k V) : LinearMap.BilinForm k (V × k) :=
  f.comp (LinearMap.fst _ _ _) (LinearMap.fst _ _ _)

def line : LinearMap.BilinForm k (V × k) :=
  LinearMap.BilinForm.comp (LinearMap.mul k k) (LinearMap.snd _ _ _) (LinearMap.snd _ _ _)

def wide : Pairing k (V × k) where
  form := horizontal J.form + line
  reg := by
    intro z h
    have m (x : V) : J.form z.1 x = 0 := by
      have t := h (x,0)
      change J.form z.1 x + z.2 * 0 = 0 at t
      rwa [mul_zero,add_zero] at t
    have t := h (0,1)
    change J.form z.1 0 + z.2 * 1 = 0 at t
    rw [m,zero_add,mul_one] at t
    exact Prod.ext (J.reg z.1 m) t
  sym := by
    constructor
    intro x y
    change J.form x.1 y.1 + x.2*y.2 = J.form y.1 x.1 + y.2*x.2
    rw [J.sym.eq,mul_comm]

def cross (z : V) : LinearMap.BilinForm k (V × k) :=
  (LinearMap.snd k V k).smulRight ((J.form z).comp (LinearMap.fst k V k))

def decorate : Forms k (V × k) (Option (ι ⊕ σ))
  | none => line
  | some (.inl i) => horizontal (A i)
  | some (.inr j) => cross J (v j)

def actual (a : (End k V)ˣ) := J.compares A B a ∧ ∀ j, a.val (v j) = w j

def enlarged := (wide J).compares (decorate J A v) (decorate J B w)

theorem contained (a : (End k (V × k))ˣ) (h : enlarged J A B v w a) : a ∈ group k V :=
  fun x y => (h.2 none x y).symm

def extend (a : (End k V)ˣ) : (End k (V × k))ˣ where
  val := a.val.prodMap 1
  inv := (a⁻¹).val.prodMap 1
  val_inv := by rw [LinearMap.prodMap_mul,Units.mul_inv,one_mul]; rfl
  inv_val := by rw [LinearMap.prodMap_mul,Units.inv_mul,one_mul]; rfl

theorem compare_up (a : (End k V)ˣ) (h : actual J A B v w a) :
    enlarged J A B v w (extend a) := by
  refine ⟨fun x y => ?_,?_⟩
  · exact congrArg (· + x.2*y.2) (h.1.1 x.1 y.1)
  rintro (_|i) x y
  · rfl
  rcases i with i|j
  · exact h.1.2 i x.1 y.1
  change x.2 * J.form (v j) y.1 = x.2 * J.form (w j) (a.val y.1)
  rw [← h.2 j,h.1.1]

theorem sign_one (a : (End k V)ˣ) (hs : extend a ∈ group k V) :
    projection (⟨_,hs⟩ : group k V) = a := by
  apply Units.ext
  apply LinearMap.ext
  intro x
  change (1:k) • a.val x = a.val x
  rw [one_smul]

end QIso.Congruence.Vector
