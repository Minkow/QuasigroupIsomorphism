import Quasigroup.DetectorMove
import Quasigroup.DetectorRealize

/-! A column of the elementary abelianization. Lifts may be nonlinear. Additivity and conjugation need hold only after application of additive scalar characters. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Detector
open Gluing Tensor AxisSteps Moving
universe u v w t i j
variable {G : Type u} [Group G] {H P : Subgroup G} {s : G}
    {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    {X : Type w} [AddCommGroup X] [DistribMulAction H X]
    {A : Type i} [AddCommGroup A] [DistribMulAction H A]
    {R : Section H V X} {D E : AddSubgroup V}
    {p : ℕ} [Fact p.Prime]
attribute [local instance high] both mapsSMul
set_option maxHeartbeats 790000

structure Column (p : ℕ) [Fact p.Prime] {G : Type u} [Group G] (H P : Subgroup G)
    (A : Type i) [AddCommGroup A] [DistribMulAction H A] where
  lift : A → P
  add : ∀ f : P → ZMod p, Homogeneous f → ∀ a b : A, f (lift (a+b)) = f (lift a) + f (lift b)
  conj : ∀ f : P → ZMod p, Homogeneous f → ∀ (g : H) (a : A),
    ∃ u : P, u.val*g.val = g.val*(lift a).val ∧ f (lift (g • a)) = f u

variable [Module (ZMod p) V] (T : Marker p H P s)
    (f : V →ₗ[ZMod p] ZMod p) (c : Column p H P A)

def look (s : G) (x : V) (u : P) := Marker.entry (s := s) f u x

theorem look_as (s : G) (x : V) (u : P) :
    look f s x u = f (delta s (delta u.val x)) := rfl

include T in
theorem look_move (g : H) (a : A) (x : V) (law : Homogeneous (look f s (g • x) (P := P))) :
    look f s (g • x) (c.lift (g • a)) = f (g • delta s (delta (c.lift a).val x)) := by
  obtain ⟨u,e,h⟩ := c.conj _ law g a
  rw [h,look_as]
  have q : delta u.val (g • x) = g.val • delta (c.lift a).val x := by
    change delta u.val (g.val • x) = _
    rw [delta_apply,delta_apply,smul_sub,←mul_smul,←mul_smul,e]
  rw [q,delta_comm (T.commutes g)]
  rfl

def reads (s : G) (x : V) (a : A) (v : V) :=
  v ∈ moved s E ∧ ∀ g : H, f (g • v) = look f s (g • x) (c.lift (g • a))

theorem reads_at {x v : V} {a : A} (h : reads (E := E) f c s x a v) :
    f v = look f s x (c.lift a) := by simpa using h.2 1

end QIso.Detector

