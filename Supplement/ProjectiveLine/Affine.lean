import Supplement.ProjectiveLine.Normalize
import Supplement.ProjectiveLine.Shears

/-!
# The affine action of a point stabilizer

If a linear transformation fixes infinity, its action on the
affine chart is t ↦ a t + b. In particular, a transformation
which has no fixed point on that chart must be a translation.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.ProjectiveLine
open Module Submodule Recognition Realization Isometry
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]

namespace Chart
variable (C : Chart K V)
  {G : Type v} [Group G] (E : Cover (Special K V) G)

theorem fixed {g : Special K V} {c : K} (t : g.val C.x = c • C.x) :
    ordinaryAction E (E.π g) C.infinity = C.infinity :=
  E.hit _ g C.nz C.top_mem (by rw [t]; exact C.infinity.line.smul_mem _ C.top_mem)

theorem move {g : Special K V} {a b d : K}
    (hx : g.val C.x = a • C.x) (hy : g.val C.y = b • C.x + d • C.y) (k : d ≠ 0)
    (t : K) : ordinaryAction E (E.π g) (C.point t) = C.point (a/d*t+b/d) := by
  apply E.hit _ g (C.nonzero t) (C.mem t)
  have h := (C.point (a/d*t+b/d)).line.smul_mem d (C.mem _)
  rw [smul_add,smul_smul,show d*(a/d*t+b/d) = t*a+b by field_simp] at h
  rw [map_add,map_smul,hx,hy,smul_smul,←add_assoc,←add_smul]
  exact h

theorem affine [Finite V] (dim : finrank K V = 2) (u : G)
    (h : ordinaryAction E u C.infinity = C.infinity) :
    ∃ a b : K, ∀ t, ordinaryAction E u (C.point t) = C.point (a*t+b) := by
  obtain ⟨g,rfl⟩ := E.onto u
  have k := E.act_mem (ordinary_admits K V) g C.top_mem
  change g.val C.x ∈ (ordinaryAction E (E.π g) C.infinity).line at k
  rw [h] at k
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp k
  obtain ⟨b,d,hb⟩ := C.expand dim (g.val C.y)
  have nz : d ≠ 0 := by
    intro p
    rw [p,zero_smul,add_zero] at hb
    have m : ordinaryAction E (E.π g) (C.point 0) = C.infinity :=
      E.hit _ g C.apart.nz C.zero_mem (by rw [←hb]; exact C.infinity.line.smul_mem b C.top_mem)
    exact C.not_top 0 ((ordinaryAction E _).injective (m.trans h.symm))
  exact ⟨_,_,C.move E ha.symm hb.symm nz⟩

variable [Finite K] [Finite V] (large : 3 < Nat.card K)
include large

theorem translation (c : K) : ∃ u : G, ordinaryAction E u C.infinity = C.infinity ∧
    ∀ t, ordinaryAction E u (C.point t) = C.point (t+c) := by
  obtain ⟨g,k,n⟩ := shift large C.apart c
  have a : g.val C.x = (1 : K) • C.x := by rwa [one_smul]
  have b : g.val C.y = c • C.x + (1 : K) • C.y := by rwa [one_smul]
  exact ⟨_,C.fixed E a,fun t => by simpa using C.move E a b one_ne_zero t⟩

theorem square {c : K} (n : c ≠ 0) : ∃ u : G, ordinaryAction E u C.infinity = C.infinity ∧
    ∀ t, ordinaryAction E u (C.point t) = C.point (c^2*t) := by
  obtain ⟨g,k,m⟩ := C.diagonal large n
  have b : g.val C.y = (0 : K) • C.x + c⁻¹ • C.y := by rwa [zero_smul,zero_add]
  exact ⟨_,C.fixed E k,fun t => by simpa [div_inv_eq_mul,sq] using C.move E k b (inv_ne_zero n) t⟩

end Chart
end QIso.Supplement.ProjectiveLine
