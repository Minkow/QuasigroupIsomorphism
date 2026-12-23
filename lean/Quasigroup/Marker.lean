import Quasigroup.CharacterLayer

/-! A block element s and a unipotent group P. For the linear
remainder we only need the absence of invariant additive characters
on P. The size bound uses |P| directly. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Moving
open Gluing Module
universe u v w i
variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
  {V : Type v} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]

variable {b : ℕ} {E : AddSubgroup V}
variable {H P : Subgroup G} {s : G}

def diff (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] (g : G) : V →ₗ[ZMod p] V :=
  ((DistribMulAction.toAddMonoidHom V g).toZModLinearMap p) - LinearMap.id

theorem diff_apply (g : G) (x : V) : diff p g x = g • x-x := rfl

def FixedImage (H : Subgroup G) (s : G) (V : Type v) [AddCommGroup V] [DistribMulAction G V] :=
  ∀ h : H, ∀ x : V, h.val • (s • x-x) = s • x-x

structure Marker (p : ℕ) [Fact p.Prime] (H P : Subgroup G) (s : G) where
  power : IsPGroup p P
  rotate : P →* P
  twist : ∀ u, s*u.val = (rotate u).val*s
  mix : ∀ f : P → ZMod p, Homogeneous f → (∀ u, f (rotate u) = f u) → ∀ u, f u = 0
  commutes : ∀ h : H, s*h.val = h.val*s
  normalizes : ∀ (h : H) (u : P), ∃ w : P, u.val*h.val = h.val*w.val

namespace Marker
variable (T : Marker p H P s) (fixed : FixedImage H s V)

include T fixed
omit [Module (ZMod p) V] in
theorem unchanged (h : H) (v : V) : s • (h.val • v) - h.val • v = s • v - v := by
  rw [← mul_smul,T.commutes,mul_smul,← smul_sub,fixed h]

theorem first [Finite V] (cost : p ≤ b) (stable : InvariantUnder H E)
    (moved : ∃ x ∈ E, s • x ≠ x) : Layer H b E := by
  obtain ⟨x,hx,ne⟩ := moved
  obtain ⟨f,t⟩ := separate p (sub_ne_zero.mpr ne)
  apply scalar (f.comp (diff p s)) stable ⟨x,hx,t⟩ _ cost
  intro g v _
  exact congrArg f (T.unchanged fixed g v)

def entry (f : V →ₗ[ZMod p] ZMod p) (u : P) :=
  f.comp ((diff p s).comp (diff p u.val))

omit fixed in
theorem entry_value (f : V →ₗ[ZMod p] ZMod p) (u : P) {x : V} (hx : s • x = x) :
    entry (s := s) f u x = f (T.rotate u • x-x) - f (u • x-x) := by
  change f (s • (u.val • x-x) - (u.val • x-x)) = f ((T.rotate u).val • x-x) - f (u.val • x-x)
  rw [smul_sub,← mul_smul,T.twist,mul_smul,hx,map_sub f (_-_)]

theorem entry_stable (f : V →ₗ[ZMod p] ZMod p) (h : H) (x : V)
    (z : ∀ u : P, entry (s := s) f u x = 0) (u : P) : entry (s := s) f u (h • x) = 0 := by
  obtain ⟨w,e⟩ := T.normalizes h u
  have eq : u.val • h.val • x - h.val • x = h.val • (w.val • x-x) := by
    rw [← mul_smul,e,mul_smul,smul_sub]
  change f (s • (u.val • h.val • x - h.val • x) - (u.val • h.val • x - h.val • x)) = 0
  rw [eq,T.unchanged fixed]
  exact z w

end Marker
end QIso.Moving
