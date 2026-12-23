import Quasigroup.ShiftReduce
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum

/-! All primary graphs are attached in parallel. No graph is
expanded on the auxiliary positions of a previous prime. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts
universe u v w r s t l
variable {G : Type u} [Group G] {A : Type v} [AddCommGroup A]
  {I : Type w} {R : Type r} [AddCommGroup R] {Z : Type s}

namespace Action
variable (P : Action G I A R)
variable {K : Type t} {B : K → Type l} [∀ k, AddCommGroup (B k)]
    (φ : ∀ k, R →+ B k)

def Points := I ⊕ (Σ k, (P.reduce (φ k)).Axis)

def step (g : G) : P.Points φ → P.Points φ
  | .inl i => Sum.inl (P.perm g i)
  | .inr ⟨k,a⟩ => Sum.inr ⟨k,g • a⟩

instance : MulAction G (P.Points φ) where
  smul := P.step φ
  one_smul y := by
    change P.step φ 1 y = y
    obtain (i|⟨k,a⟩) := y
    · rw [step,map_one,Equiv.Perm.one_apply]
    rw [step,one_smul]
  mul_smul g h y := by
    change P.step φ (g*h) y = P.step φ g (P.step φ h y)
    obtain (i|⟨k,a⟩) := y
    · rw [step,step,step,map_mul,Equiv.Perm.mul_apply]
    rw [step,step,step,mul_smul]

theorem kills {g : G} {a : A} (fix : P.perm g = 1) (e : P.offset g = imageRows P.L a)
    (p : P.Points φ) : g • p = p := by
  change P.step φ g p = p
  obtain (i|⟨k,b⟩) := p
  · rw [step,fix,Equiv.Perm.one_apply]
  obtain ⟨s,t⟩ := P.reduce_translation (φ k) fix e
  rw [step,(P.reduce (φ k)).trivial s t]

variable (b c : Pattern I R Z)

def paint : P.Points φ → Option Z ⊕ Prop
  | .inl i => .inl (b.label i)
  | .inr ⟨k,a⟩ => .inr ((P.reduce (φ k)).Mark (b.reduce (φ k)) a)

def Coarse (g : G) := P.Labels b c g ∧
  ∀ k, (P.reduce (φ k)).Honors (b.reduce (φ k)) (c.reduce (φ k)) g

theorem paint_iff (g : G) :
    (∀ i : P.Points φ, P.paint φ b i = P.paint φ c (g • i)) ↔ P.Coarse φ b c g := by
  constructor
  · intro h
    exact ⟨fun i => Sum.inl.inj (h (Sum.inl i)),
      fun k a => Iff.of_eq (Sum.inr.inj (h (Sum.inr ⟨k,a⟩)))⟩
  rintro ⟨h,l⟩ (i|⟨k,a⟩)
  · exact congrArg Sum.inl (h i)
  exact congrArg Sum.inr (propext (l k a))

variable {P b c}

theorem Exact.coarse {g : G} (h : P.Exact b c g) : P.Coarse φ b c g :=
  ⟨h.1,fun k => (h.reduce (φ k)).honors⟩

end Action
end QIso.Shifts
