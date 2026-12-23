import Quasigroup.NormAnswer

/-! Transport a ring involution and an entire norm answer along
a ring equivalence. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Congruence.Transport
open Glue
universe u v
variable {R : Type u} [Ring R] [StarRing R] {S : Type v} [Ring S] (e : R ≃+* S)

def move : StarRing S where
  star a := e (star (e.symm a))
  star_involutive a := by
    change e (star (e.symm (e (star (e.symm a))))) = _
    rw [e.symm_apply_apply,star_star,e.apply_symm_apply]
  star_add a b := by
    rw [map_add,star_add,map_add]
  star_mul a b := by
    rw [map_mul,star_mul,map_mul]

theorem preserves (a : R) : letI := move e; star (e a) = e (star a) := by
  change e (star (e.symm (e a))) = _
  rw [e.symm_apply_apply]

abbrev forward := Units.mapEquiv e.toMulEquiv

theorem valid (h : R) (x : Rˣ) :
    letI := move e
    answers (e h) (forward e x) ↔ answers h x := by
  letI := move e
  rw [answers,answers,← map_inv]
  change star (e x⁻¹.val) * e x⁻¹.val = e h ↔ _
  rw [preserves,← map_mul,e.injective.eq_iff]
  rfl

def back (h : R) (a : letI := move e; Answer (e h)) : Answer h := by
  letI := move e
  let f := (forward e).symm.toMonoidHom
  refine ⟨_,a.property.send f 1 ?_⟩
  intro g
  constructor
  · intro hg
    exact ⟨forward e g,(one_mul _).trans ((forward e).symm_apply_apply _),(valid e h g).mpr hg⟩
  rintro ⟨x,eq,hx⟩
  rw [one_mul] at eq
  subst g
  exact (valid e h (f x)).mp (by change answers _ (forward e ((forward e).symm x))
                                 rw [(forward e).apply_symm_apply]; exact hx)

end QIso.Congruence.Transport
