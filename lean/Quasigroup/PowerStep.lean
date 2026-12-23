import Quasigroup.StarReduction

/-! The actual radical-power step and the annihilator of its
obstruction module. The terminal zero ideal recovers the original
unit equation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence.Filtration
open TwoSidedIdeal
universe u
variable {R : Type u} [Ring R] (I : TwoSidedIdeal R)

theorem deeper (n : ℕ) : power I (n+1) ≤ I := into I _

def radicalAt (n : ℕ) : TwoSidedIdeal (RingAt (power I n)) :=
  TwoSidedIdeal.ker (forget I (power I n) (into I n))

theorem radical_iff (n : ℕ) (x : R) :
    cut (power I n) x ∈ radicalAt I n ↔ x ∈ I :=
  (TwoSidedIdeal.mem_ker _).trans (killed I x)

variable [StarRing R]
def advance (h : Stable I) (n : ℕ) :
    letI := adjoint _ (stable I h (n+1))
    letI := adjoint _ (stable I h n)
    Step (RingAt (power I (n+1))) (RingAt (power I n)) :=
  step _ _ (stable I h n) (stable I h (n+1)) (down I n)
    (fun _ hx _ hy => square I n hx hy)

theorem kill (h : Stable I) (n : ℕ) :
    letI := adjoint _ (stable I h (n+1))
    letI := adjoint _ (stable I h n)
    let D := advance I h n
    ∀ z ∈ D.layer.J, ∀ t ∈ radicalAt I (n+1), z*t = 0 := by
  letI := adjoint _ (stable I h (n+1))
  letI := adjoint _ (stable I h n)
  intro D z hz t ht
  obtain ⟨x,rfl⟩ := onto _ z
  obtain ⟨y,rfl⟩ := onto _ t
  rw [D.in_layer] at hz
  change cut (power I n) x = 0 at hz
  rw [← map_mul,killed]
  exact right I n ((killed _ _).mp hz) ((radical_iff _ _ _).mp ht)

def scalars (h : Stable I) (n : ℕ) :
    letI := adjoint _ (stable I h (n+1))
    letI := adjoint _ (stable I h n)
    Module ((radicalAt I (n+1)).ringCon.Quotient)ᵐᵒᵖ (advance I h n).layer.space := by
  letI := adjoint _ (stable I h (n+1))
  letI := adjoint _ (stable I h n)
  exact (advance I h n).layer.scalars _ (kill I h n)

abbrev unitCut := Units.map (cut I).toMonoidHom

theorem last (nil : I = ⊥) (hi : Stable I) (t : R) :
    letI := adjoint I hi
    (∃ u, norm u = cut I t) ↔ ∃ y, norm y = t := by
  letI := adjoint I hi
  have inj : Function.Injective (cut I) := by
    intro x y h
    have h₁ := (I.rel_iff _ _).mp (I.ringCon.eq.mp h)
    rwa [nil,TwoSidedIdeal.mem_bot,sub_eq_zero] at h₁
  have surj : Function.Surjective (unitCut I) := by
    apply units_onto _ (onto I)
    intro x hx
    rw [inj (hx.trans (map_zero _).symm)]
    exact ⟨1,pow_one _⟩
  have norm_eq (y : Rˣ) : norm (unitCut I y) = cut I (norm y) := rfl
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨y,rfl⟩ := surj u
    exact ⟨_,inj ((norm_eq y).symm.trans hu)⟩
  rintro ⟨y,rfl⟩
  exact ⟨_,norm_eq y⟩

end QIso.Congruence.Filtration
