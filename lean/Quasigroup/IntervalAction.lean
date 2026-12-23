import Quasigroup.CentralSum
import Quasigroup.AdjointWord

/-! Conjugation on each slot gives a genuine group action on the
window. The adjoint word operators transform by conjugation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Weighted
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {x y z : G}

variable {H : Subgroup G} [H.Normal] {i j k n s : ℕ}

variable {M : Type v} [AddCommGroup M] {f : G → M}

namespace Segment
variable (V : Segment H s n M)

theorem stable (g : G) (m : x ∈ level H i) : byElt g x ∈ level H i :=
  (inferInstance : (level H i).Normal).conj_mem x m g

theorem acting (g : G) : ∃ a : AddMonoid.End M,
    ∀ j, Within s n j → ∀ x ∈ level H j, a (V.φ j x) = V.φ j (byElt g x) := by
  apply V.make (fun j x => V.φ j (byElt g x))
  intro j _
  constructor
  · intro x y a b
    rw [by_mul,(V.read _).mul (stable g a) (stable g b)]
  intro x a
  exact (V.read _).kill (stable g a)

def act (g : G) : AddMonoid.End M := (V.acting g).choose

theorem action (g : G) (a : x ∈ level H i) :
    V.act g (V.φ i x) = V.φ i (byElt g x) := by
  by_cases h : Within s n i
  · exact (V.acting g).choose_spec _ h _ a
  rw [V.outside i h,V.outside i h,map_zero]

def rho : G →* AddMonoid.End M where
  toFun := V.act
  map_one' := by
    apply V.ext
    intro j _ y m
    rw [V.action 1 m,byElt,one_mul,inv_one,mul_one]
    rfl
  map_mul' g h := by
    apply V.ext
    intro j _ y m
    change V.act (g*h) _ = V.act g (V.act h _)
    rw [V.action (g*h) m,V.action h m,V.action g (stable h m)]
    simp [byElt,mul_assoc]

theorem equivariance (g : G) (a : x ∈ level H i) :
    V.ad i (byElt g x) * V.rho g = V.rho g * V.ad i x := by
  apply V.ext
  intro j h y b
  change V.ad i _ (V.act g _) = V.act g (V.ad i _ _)
  rw [V.action g b,V.apply (stable g a) (stable g b) h.1,
    V.apply a b h.1,V.action g (combine a b)]
  exact congrArg (V.φ (i+j)) (conjugate_commutatorElement x y g).symm

theorem conjugate (g : G) (a : x ∈ level H i) :
    V.rho g * V.ad i x * V.rho g⁻¹ = V.ad i (byElt g x) := by
  rw [←V.equivariance g a,mul_assoc,←map_mul,mul_inv_cancel,map_one,mul_one]

theorem preserved (g : G) {a : AddMonoid.End M} (p : a ∈ V.L i) :
    V.rho g * a * V.rho g⁻¹ ∈ V.L i := by
  by_cases h : 0 < i
  · obtain ⟨x,q,rfl⟩ := V.rep h p
    rw [V.conjugate g q]
    exact V.entry h (stable _ q)
  have e : a = 0 := by simpa [L,h] using p
  simp [e]

end Segment
end QIso.Weighted
