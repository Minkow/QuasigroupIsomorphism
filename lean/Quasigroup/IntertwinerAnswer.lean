import Quasigroup.Commutant
import Quasigroup.NormTower

/-! From norm solutions in the actual commutant to every simultaneous
isometric intertwiner in the original star ring. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence
universe u v
variable {R : Type u} [Ring R] [StarRing R] {ι : Type v}
    {X Y Z : ι → R} {a b : Rˣ}

open Glue

theorem target_unit (h : Both X Y a) : IsUnit (target h) := by
  let u : Rˣ :=
    { val := norm a
      inv := (↑a⁻¹:R) * star (↑a⁻¹:R)
      val_inv := by
        unfold norm
        rw [← mul_assoc,mul_assoc (star (a:R)),Units.mul_inv,mul_one,
          ← star_mul,Units.inv_mul,star_one]
      inv_val := by
        unfold norm
        rw [← mul_assoc,mul_assoc (↑a⁻¹:R),← star_mul,Units.mul_inv,star_one,
          mul_one,Units.inv_mul] }
  have e : Both X X u := (central_iff X _).mp (target h).property
  exact ⟨inside e,rfl⟩

def isometry (X Y : ι → R) (g : Rˣ) := Intertwines X Y g ∧ norm g = 1

theorem equivalent (h : Both X Y a) (x : (central X)ˣ) :
    answers (target h) x ↔ norm (a*includeUnit X x) = 1 := by
  have step := norm_solution a (includeUnit X x⁻¹)
  rw [map_inv,inv_inv] at step
  rw [step,answers,Subtype.ext_iff]
  exact eq_comm

theorem parametrized (h : Both X Y a) (g : Rˣ) :
    isometry X Y g ↔ ∃ x, a*includeUnit X x = g ∧ answers (target h) x := by
  constructor
  · rintro ⟨s,e⟩
    have t := h.inv.mul (both_of_isometry s e)
    have lift : a * includeUnit X (inside t) = g := by rw [back,mul_inv_cancel_left]
    exact ⟨_,lift,(equivalent h _).mpr (by rw [lift,e])⟩
  rintro ⟨x,rfl,t⟩
  exact ⟨(h.mul (included X x)).1,(equivalent h _).mp t⟩

def restore (h : Both X Y a) (result : Answer (target h)) :
    {w : Reply Rˣ // w.Correct (isometry X Y)} :=
  ⟨_,result.property.send (includeUnit X) a (parametrized h)⟩

theorem no_joint (miss : ¬∃ u, Both X Y u) :
    (Reply.no).Correct (isometry X Y) :=
  Reply.rejected.mpr (fun ⟨u,t⟩ => miss ⟨u,both_of_isometry t.1 t.2⟩)

open Filtration

def congruence (h : Both X Y a) (I : TwoSidedIdeal (central X)) (hi : Stable I)
    (k : ℕ) (nil : power I k = ⊥) (base : LevelAnswer I hi (target h) 0)
    (F : ∀ n < k, Task I hi n) :
    {w : Reply Rˣ // w.Correct (isometry X Y)} :=
  restore h (normTower I hi (target h) (self_adjoint h) k nil base F)

end QIso.Congruence
