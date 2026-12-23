import Quasigroup.DetectorIndirect
import Quasigroup.DetectorBound

/-! A nonzero first difference produces either a moving section or a single Hom section over that same moving image. -/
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

def Enough (P : Subgroup G) :=
  ∀ f : P → ZMod p, Homogeneous f → (∃ u, f u ≠ 0) →
    ∃ i : I, ∃ c : Column p H P (N i).U, ∃ a, f (c.lift a) ≠ 0

variable {N}
include T inc keep in
theorem witness [Finite V] (d : Carrier R D) (stable : InvariantUnder H E)
    (columns : Enough N P) (ne : ∃ (u : P) (x : V), x ∈ D ∧ u • x ≠ x) :
    In H (moved s E) X ∨ ∃ i, In H (maps (N i).U (moved s E)) X := by
  by_cases k : ∃ x ∈ D, s • x ≠ x
  · exact Or.inl ((direct d inc T.commutes k).capture d)
  push Not at k
  obtain ⟨z,m,u,x,hx,e⟩ := character P (D : Set V) T.power ne
  have h (y : V) (hy : y ∈ D) : Homogeneous (look z s y (P := P)) :=
    T.entry_law z (k y hy) (m y hy)
  obtain ⟨i,a,b,t⟩ := columns _ (h x hx) (T.entry_nonzero z (k x hx) (m x hx) e)
  exact Or.inr ⟨i,(indirect T z a h d.inv inc keep stable ⟨x,hx,b,t⟩).capture d⟩

omit [Module (ZMod p) V] in
theorem not_zero (d : Carrier R D) [Nontrivial X] : D ≠ ⊥ := by
  intro eq
  obtain ⟨x,nx⟩ := exists_ne (0 : X)
  obtain ⟨v,m,e⟩ := d.full x
  rw [eq,AddSubgroup.mem_bot] at m
  subst v; exact nx (R.unique e R.zero)

end QIso.Detector

