import Quasigroup.DetectorWitness

/-! The strict bound has the correct base case. At depth zero the moving space must vanish, so no extra tensor factor is charged. -/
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

variable [Module (ZMod p) V] (T : Marker p H P s)
    (f : V →ₗ[ZMod p] ZMod p) (c : Column p H P A)
    (law : ∀ x ∈ D, Homogeneous (look f s x (P := P)))
    (inv : InvariantUnder H D) (inc : D ≤ E) (keep : InvariantUnder P E)

variable {I : Type j} (N : I → Space.{u,i} p H) {n : ℕ}

def Strict (n : ℕ) (E : AddSubgroup V) := E ≠ ⊥ → 0 < n ∧ Bound N (n-1) E

variable {N}
omit [Module (ZMod p) V] in
theorem nonzero [Nontrivial X] (h : In H E X) : E ≠ ⊥ := by
  rintro rfl
  obtain ⟨L,l⟩ := h
  obtain ⟨x,k⟩ := exists_ne (0 : X)
  obtain ⟨v,e⟩ := L.onto x
  have z : v = 0 := AddSubgroup.mem_bot.mp (l ⟨x,e⟩)
  subst v; exact k (L.unique e L.zero)

omit [Module (ZMod p) V] in
theorem nonzero_maps [Nontrivial X] (h : In H (maps A E) X) : E ≠ ⊥ := by
  rintro rfl
  obtain ⟨L,l⟩ := h
  obtain ⟨x,k⟩ := exists_ne (0 : X)
  obtain ⟨v,e⟩ := L.onto x
  have z : v = 0 := DFunLike.ext _ _ (fun a => AddSubgroup.mem_bot.mp (l ⟨x,e⟩ a))
  subst v; exact k (L.unique e L.zero)

include T inc keep in
theorem charge [Finite V] {Y : Type v} [AddCommGroup Y] [DistribMulAction H Y]
    {L : Section H V Y} (d : Carrier L D) (stable : InvariantUnder H E)
    (columns : Enough N P) (ne : ∃ (u : P) (x : V), x ∈ D ∧ u • x ≠ x)
    (sx : Simple H Y) (less : Strict N n (moved s E)) : Degree N n Y := by
  letI := sx.1
  rcases witness T inc keep d stable columns ne with h|⟨i,h⟩
  · obtain ⟨_,b⟩ := less (nonzero h)
    exact (b sx h).more (Nat.sub_le _ _)
  obtain ⟨l,b⟩ := less (nonzero_maps h)
  exact (b.hom (moved_stable stable T.commutes) i sx h).more (by omega)

end QIso.Detector

