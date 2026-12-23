import Quasigroup.WindowQuotient
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Field.ZMod

/-! Passage from a short formal span to a faithful system of directions.
We divide out exactly the vectors whose observation is zero. A prime
exponent permits an additive section back into the formal span. -/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy.Window
open Law Prob
variable {Ω G : Type*} [AddCommGroup G] {W : Window G}
  {D : AddSubgroup G} {p r t : ℕ}

structure Packed (W : Window G) (D : AddSubgroup G) (r : ℕ) : Prop where
  short : ∀ x : D, W.size x.val ≤ r
  cap : r ≤ W.radius

theorem packed_span [NeZero p] (hP : ∀ x : G, p • x = 0)
    {X : Ω → G} (hx : W.Fits X 1) (w : Mask.Samples Ω t)
    (cap : t*2 ≤ W.radius) : W.Packed (Mask.span X w) (t*2) := by
  refine ⟨?_,cap⟩
  rintro ⟨x,hx'⟩
  rw [Mask.span,← combine_range hP] at hx'
  obtain ⟨c,rfl⟩ := hx'
  have h := W.uniform_sum univ (fun i => (c i).val • Mask.diff X w i) (r := 2)
    (fun i _ => (W.scale _ _).trans ((W.sub _ _).trans (Nat.add_le_add (hx _) (hx _))))
  simpa only [card_univ,Fintype.card_fin] using h

namespace Packed
variable (B : W.Packed D r)

def null : AddSubgroup D where
  carrier := {x | W.view x.val = W.view 0}
  zero_mem' := rfl
  add_mem' := by
    intro x y hx hy
    have h := W.merge ((B.short x).trans B.cap) (W.zero.le.trans (Nat.zero_le _))
      ((B.short y).trans B.cap) (W.zero.le.trans (Nat.zero_le _)) hx hy
    simpa only [zero_add] using h
  neg_mem' := by
    intro x hx
    have h := (W.negate ((B.short x).trans B.cap) (W.zero.le.trans (Nat.zero_le _))).mpr hx
    simpa only [neg_zero] using h

abbrev Directions := D ⧸ B.null

def project : D →+ B.Directions := QuotientAddGroup.mk' B.null

theorem onto : Function.Surjective B.project := QuotientAddGroup.mk'_surjective B.null

theorem observed (x y : D) :
    B.project x = B.project y ↔ W.view x.val = W.view y.val := by
  have h := W.translate (x-y : D).val 0 y.val ((B.short _).trans B.cap)
    (W.zero.le.trans (Nat.zero_le _)) ((B.short _).trans B.cap)
  change W.view (x.val-y.val+y.val) = W.view (0+y.val) ↔ _ at h
  rw [sub_add_cancel,zero_add] at h
  exact QuotientAddGroup.eq_iff_sub_mem.trans h.symm

def read : B.Directions → G :=
  Quotient.lift (fun x : D => W.view x.val)
    (fun x y h => (B.observed x y).mp (Quotient.sound h))

theorem read_project (x : D) : B.read (B.project x) = W.view x.val := rfl

theorem read_inj : Function.Injective B.read := by
  intro x y
  obtain ⟨x,rfl⟩ := B.onto x
  obtain ⟨y,rfl⟩ := B.onto y
  exact (B.observed _ _).mpr

theorem exponent (hP : ∀ x : G, p • x = 0) (x : B.Directions) : p • x = 0 := by
  obtain ⟨x,rfl⟩ := B.onto x
  rw [← map_nsmul,show p • x = 0 from Subtype.ext (hP x.val),map_zero]

variable [Fact p.Prime]

theorem split_linear {K A B : Type*} [Field K] [AddCommGroup A] [AddCommGroup B]
    [Module K A] [Module K B] (f : A →ₗ[K] B) (hf : Function.Surjective f) :
    ∃ g : B →+ A, ∀ x, f (g x) = x := by
  have hr : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hf
  obtain ⟨g,hg⟩ := f.exists_rightInverse_of_surjective hr
  exact ⟨g.toAddMonoidHom,fun x => LinearMap.congr_fun hg x⟩

theorem split_prime {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (hA : ∀ x : A, p • x = 0) (hB : ∀ y : B, p • y = 0)
    (f : A →+ B) (hf : Function.Surjective f) :
    ∃ g : B →+ A, ∀ x, f (g x) = x := by
  letI := AddCommGroup.zmodModule hA
  letI := AddCommGroup.zmodModule hB
  exact split_linear (f.toZModLinearMap p) hf

theorem splitting (hP : ∀ x : G, p • x = 0) :
    ∃ g : B.Directions →+ D, ∀ x, B.project (g x) = x :=
  split_prime (fun x : D => show p • x = 0 from Subtype.ext (hP x.val)) (B.exponent hP)
    B.project B.onto

def lift (hP : ∀ x : G, p • x = 0) : B.Directions →+ D := (B.splitting hP).choose

theorem right_inv (hP : ∀ x : G, p • x = 0) (x : B.Directions) :
    B.project (B.lift hP x) = x := (B.splitting hP).choose_spec x

def actual (hP : ∀ x : G, p • x = 0) : W.Space B.Directions r where
  rep x := (B.lift hP x).val
  short x := B.short _
  zero := by simp
  plus x y := by simp
  unique := by
    intro x y he
    have h := (B.observed (B.lift hP x) (B.lift hP y)).mpr he
    rwa [right_inv,right_inv] at h

theorem lift_law (hP : ∀ x : G, p • x = 0) (x : D) :
    W.view ((B.actual hP).rep (B.project x)) = W.view x.val :=
  (B.observed _ _).mp (B.right_inv hP _)

theorem lift_add (hP : ∀ x : G, p • x = 0) (x y : B.Directions) :
    (B.actual hP).rep (x+y) = (B.actual hP).rep x + (B.actual hP).rep y := by
  simp [actual]

theorem lift_zero (hP : ∀ x : G, p • x = 0) : (B.actual hP).rep 0 = 0 := by
  simp [actual]

end Packed
end QIso.Entropy.Window
