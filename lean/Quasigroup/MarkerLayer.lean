import Quasigroup.Marker

/-! One small invariant layer if P moves any vector of E. If s
fixes E, subtract a character from its conjugate. This allows the
invariance of a functional to be used only on first differences. -/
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

namespace Marker
variable (T : Marker p H P s)

include T

theorem entry_law (f : V →ₗ[ZMod p] ZMod p) {x : V} (hx : s • x = x)
    (law : Homogeneous (fun u : P => f (u • x-x))) :
    Homogeneous (fun u : P => entry (s := s) f u x) := by
  intro a b
  dsimp only
  rw [T.entry_value f _ hx,T.entry_value f _ hx,T.entry_value f _ hx,map_mul]
  have e := law a b
  have d := law (T.rotate a) (T.rotate b)
  dsimp only at e d
  rw [e,d]
  abel

theorem entry_nonzero (f : V →ₗ[ZMod p] ZMod p) {x : V} (hx : s • x = x)
    (law : Homogeneous (fun u : P => f (u • x-x))) {a : P} (ne : f (a • x-x) ≠ 0) :
    ∃ u : P, entry (s := s) f u x ≠ 0 := by
  by_contra! null
  apply ne
  refine T.mix _ law ?_ a
  intro u
  exact sub_eq_zero.mp ((T.entry_value f u hx).symm.trans (null u))

theorem layer [Finite P] [Finite V]
    (fixed : FixedImage H s V) (cost : p ≤ b) (cap : Nat.card P ≤ b)
    (stable : InvariantUnder H E) (moved : ∃ (u : P) (x : V), x ∈ E ∧ u • x ≠ x) :
    Layer H b E := by
  by_cases h : ∃ x ∈ E, s • x ≠ x
  · exact T.first fixed cost stable h
  push Not at h
  obtain ⟨f,law,a,x,hx,ne⟩ := character P (E : Set V) T.power moved
  exact read_characters T.power cap (entry (s := s) f) stable
    (fun y hy => T.entry_law f (h _ hy) (law y hy))
    ⟨x,hx,T.entry_nonzero f (h x hx) (law x hx) ne⟩
    (fun g y _ => T.entry_stable fixed f g y)

end Marker
end QIso.Moving
