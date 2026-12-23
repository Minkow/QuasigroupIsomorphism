import Quasigroup.ClusterResidue

/-! Each restriction is a linear functional on its own prime slot. The executable list stores those functionals as arrays. -/
set_option autoImplicit false
namespace QIso.Cluster
open Finset
universe u v w t s i j
variable {n p : ℕ} [NeZero n] [NeZero p]
variable {X : Type u} [AddCommGroup X] {G : Type v} [AddCommGroup G] [Fintype G]
  (ι : G →+ X)

def restrict (p : ℕ) (f : X → ZMod n) (u : G) := digit p (f (ι u))

def projected (p : ℕ) (S : Finset (X → ZMod n)) := S.image (restrict ι p)

omit [NeZero p] [NeZero n] in
theorem projected_bound (p : ℕ) (S : Finset (X → ZMod n)) :
    (projected ι p S).card ≤ S.card := card_image_le

def Actual (S : Finset (X → ZMod n)) :=
  ∀ f ∈ S, ∃ L : X →+ ZMod n, ⇑L = f

variable [Module (ZMod p) G] {S : Finset (X → ZMod n)}

omit [NeZero p] in
theorem linear (a : Actual S) {u : G → ZMod p} (m : u ∈ projected ι p S) :
    ∃ L : G →ₗ[ZMod p] ZMod p, ⇑L = u := by
  obtain ⟨f,h,rfl⟩ := mem_image.mp m
  obtain ⟨g,rfl⟩ := a f h
  exact ⟨primeRow p (g.comp ι),rfl⟩

omit [Fintype G] in
theorem restrict_zero (L : X →+ ZMod n) (x : G) :
    restrict ι p L x = 0 ↔ L (ι x) = 0 :=
  row_zero (L.comp ι) x

omit [NeZero p] [Fintype G] [NeZero n] in
theorem digit_change {m : ℕ} [NeZero m] (e : n = m) (x : ZMod n) :
    digit p (ZMod.ringEquivCongr e x) = digit p x := by
  subst m
  rw [← ZMod.natCast_zmod_val x,map_natCast]

omit [NeZero p] [Fintype G] [Module (ZMod p) G] [NeZero n] in
theorem restrict_change {U : Type w} [AddCommGroup U] {V : Type t} [AddCommGroup V]
    {m : ℕ} [NeZero m] (e : n = m) (a : X ≃+ U) (b : G ≃+ V) (κ : V →+ U)
    (k : ∀ x, κ (b x) = a (ι x)) (f : X → ZMod n) (x : G) :
    restrict κ p (AddEquiv.arrowCongr a.toEquiv (ZMod.ringEquivCongr e).toAddEquiv f)
      (b x) = restrict ι p f x := by
  rw [restrict,k]
  change digit p (ZMod.ringEquivCongr e (f (a.symm (a (ι x))))) = _
  rw [digit_change,AddEquiv.symm_apply_apply]
  rfl

end QIso.Cluster

