import Quasigroup.DetectorAction
import Quasigroup.MarkerLayer

/-! The first branch uses the moving image directly, including in characteristic two. No idempotent or diagonalization is required. -/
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

def delta (s : G) : V →+ V := DistribMulAction.toAddMonoidHom V s - AddMonoidHom.id V

theorem delta_apply (s : G) (v : V) : delta s v = s • v - v := rfl

def moved (s : G) (E : AddSubgroup V) := E.map (delta s)

theorem delta_in (s : G) {v : V} (h : v ∈ E) : delta s v ∈ moved s E :=
  ⟨v,h,rfl⟩

theorem delta_comm {g : G} (e : s*g = g*s) (v : V) :
    delta s (g • v) = g • delta s v := by
  rw [delta_apply,delta_apply,smul_sub,←mul_smul,←mul_smul,e]

theorem moved_stable (h : InvariantUnder H E)
    (c : ∀ g : H, s*g.val = g.val*s) : InvariantUnder H (moved s E) := by
  rintro g _ ⟨v,hv,rfl⟩
  exact ⟨_,h g v hv,delta_comm (c g) v⟩

def direct (d : Carrier R D) (le : D ≤ E) (c : ∀ g : H, s*g.val = g.val*s)
    (ne : ∃ x ∈ D, s • x ≠ x) : Reading H D (moved s E) where
  rel := fun x v => x ∈ D ∧ delta s x = v
  zero := ⟨D.zero_mem,map_zero _⟩
  sub := fun ⟨h,a⟩ ⟨k,b⟩ => ⟨D.sub_mem h k,by rw [map_sub,a,b]⟩
  equiv := by
    rintro g x _ ⟨h,rfl⟩
    exact ⟨d.inv g x h,delta_comm (c g) x⟩
  lands := by rintro x _ ⟨h,rfl⟩; exact delta_in s (le h)
  total := fun x hx => ⟨_,hx,rfl⟩
  sees := by
    obtain ⟨x,h,k⟩ := ne
    exact ⟨x,h,fun a => k (sub_eq_zero.mp a.2)⟩

theorem moved_zero (s : G) (z : ∀ x ∈ E, s • x = x) : moved s E = ⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact AddSubgroup.mem_bot.mpr (sub_eq_zero.mpr (z x hx))

end QIso.Detector

