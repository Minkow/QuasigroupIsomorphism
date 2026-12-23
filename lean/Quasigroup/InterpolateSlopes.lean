import Quasigroup.InterpolateCertified

/-! Output actual additive homomorphisms, forgetting the intercept only after the agreement test. Equality is decided pointwise. -/
set_option autoImplicit false
namespace QIso.Interpolate
open Finset Sampler
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
variable {R : X → Finset Y} {b : ℕ} {xs : List X}

local instance homEq : DecidableEq (X →+ Y) := fun f g =>
  if e : ∀ x, f x = g x then isTrue (AddMonoidHom.ext e)
  else isFalse (fun h => e fun x => by rw [h])

theorem valid {f : X → Y} (h : f ∈ solve b xs R) : Aff f := by
  unfold solve at h
  split at h
  · exact (notMem_empty _ h).elim
  split at h
  · exact ((check_iff _).mp (mem_filter.mp h).2).1
  exact (sound h).1

def linearPart (f : X → Y) (a : Aff f) : X →+ Y where
  toFun x := f x - f 0
  map_zero' := sub_self _
  map_add' x y := by
    change f (x+y)-f 0 = _
    rw [eq_sub_of_add_eq ((affine_iff f).mp a x y)]
    abel

def slopes (b : ℕ) (xs : List X) (R : X → Finset Y) : Finset (X →+ Y) :=
  (solve b xs R).attach.image (fun f => linearPart f.val (valid f.property))

theorem slopes_bound (b : ℕ) (xs : List X) (R : X → Finset Y) :
    (slopes b xs R).card ≤ (solve b xs R).card :=
  card_image_le.trans_eq card_attach

theorem slope_iff (full : ∀ x, x ∈ xs) (L : X →+ Y) :
    L ∈ slopes b xs R ↔ ∃ c : Y, Fintype.card X ≤ b*(winning R (fun x => L x + c)).card := by
  rw [slopes,mem_image]
  constructor
  · rintro ⟨f,_,rfl⟩
    refine ⟨f.val 0,?_⟩
    have e : (fun x => linearPart f.val (valid f.property) x + f.val 0) = f.val :=
      funext (fun _ => sub_add_cancel _ _)
    rw [e]
    exact ((solve_iff full f.val).mp f.property).2
  rintro ⟨c,h⟩
  have k := (solve_iff (R := R) (b := b) full _).mpr
    (And.intro (show Aff (fun x => L x+c) from ⟨L,c,fun _ => rfl⟩) h)
  refine ⟨⟨_,k⟩,mem_attach _ _,?_⟩
  ext x
  change L x+c-(L 0+c) = L x
  rw [map_zero,zero_add,add_sub_cancel_right]

end QIso.Interpolate

