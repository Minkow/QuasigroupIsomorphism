import Supplement.Index.Find

/-!
# Detection and transport on generators

We verify class at most two on generators. The characters can be
transported by conjugations whose images of generators are known.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index
open Subgroup MulAction
universe u v w
variable {G : Type u} [Group G] {Z : Type v} [CommGroup Z] {X : Type w} [MulAction G X]

variable {S : Set G}

theorem two_of_set (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, Commute c ⁅a,b⁆) : Two (closure S) := by
  let L := closure S
  let π := QuotientGroup.mk' (center L)
  have m {a b : G} (ha : a ∈ S) (hb : b ∈ S) :
      Commute (π ⟨a,subset_closure ha⟩) (π ⟨b,subset_closure hb⟩) := by
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [←map_commutatorElement]
    apply (QuotientGroup.eq_one_iff _).mpr
    apply mem_center_iff.mpr
    rintro ⟨z,w⟩
    apply Subtype.ext
    change Commute z ⁅a,b⁆
    induction w using closure_induction with
    | mem z t => exact h _ ha _ hb _ t
    | one => exact Commute.one_left _
    | mul _ _ _ _ p q => exact p.mul_left q
    | inv _ _ p => exact p.inv_left
  intro a b
  apply (QuotientGroup.eq_one_iff _).mp
  change π ⁅a,b⁆ = 1
  rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
  suffices ∀ (x y : G) (p : x ∈ closure S) (q : y ∈ closure S), Commute (π ⟨x,p⟩) (π ⟨y,q⟩) from
    this _ _ a.property b.property
  intro x y p q
  induction p,q using closure_induction₂ with
  | mem _ _ t s => exact m t s
  | one_left =>
    rw [show (⟨1,_⟩ : L) = 1 from rfl,map_one]
    exact Commute.one_left _
  | one_right =>
    rw [show (⟨1,_⟩ : L) = 1 from rfl,map_one]
    exact Commute.one_right _
  | mul_left x y z hx hy hz p q =>
    rw [show (⟨x*y,_⟩ : L) = ⟨x,hx⟩ * ⟨y,hy⟩ from rfl,map_mul]
    exact p.mul_left q
  | mul_right y z x hy hz hx p q =>
    rw [show (⟨y*z,_⟩ : L) = ⟨y,hy⟩ * ⟨z,hz⟩ from rfl,map_mul]
    exact p.mul_right q
  | inv_left x y hx hy p =>
    rw [show (⟨x⁻¹,_⟩ : L) = (⟨x,hx⟩ : L)⁻¹ from rfl,map_inv]
    exact p.inv_left
  | inv_right x y hx hy p =>
    rw [show (⟨y⁻¹,_⟩ : L) = (⟨y,hy⟩ : L)⁻¹ from rfl,map_inv]
    exact p.inv_right

theorem detects (χ : closure S →* Z) (nz : χ ≠ 1) :
    ∃ a, ∃ h : a ∈ S, χ ⟨a,subset_closure h⟩ ≠ 1 := by
  by_contra! t
  apply nz
  have l : closure S ≤ χ.ker.map (closure S).subtype := by
    apply (closure_le _).mpr
    intro a h
    exact ⟨⟨a,subset_closure h⟩,t a h,rfl⟩
  apply MonoidHom.ext
  intro u
  obtain ⟨v,m,e⟩ := l u.property
  have a : v = u := Subtype.ext e
  subst v
  exact m

theorem pull {H : Subgroup G} (g : G) (d : ∀ a ∈ H, g * a * g⁻¹ ∈ H)
    (χ : Support H X Z) :
    ∃ ψ : Support H X Z, ∀ (a b : H), g * a.val * g⁻¹ = b.val →
      ψ.val a = χ.val b := by
  let c := (MulAut.conj g).toMonoidHom
  let f := (c.comp H.subtype).codRestrict H (fun a => d _ a.property)
  obtain ⟨x,h⟩ := χ.property
  refine ⟨⟨χ.val.comp f,g⁻¹ • x,?_⟩,fun a b z => congrArg χ.val (show f a = b from Subtype.ext z)⟩
  intro a m
  apply h (x := f a)
  change (g * a.val * g⁻¹) • x = x
  rw [mul_smul,mul_smul,show a.val • g⁻¹ • x = g⁻¹ • x from m,smul_inv_smul]

theorem transport (g : G) (d : ∀ a ∈ S, g * a * g⁻¹ ∈ closure S)
    (χ : Support (closure S) X Z) :
    ∃ ψ : Support (closure S) X Z, ∀ (a b : closure S), g * a.val * g⁻¹ = b.val →
      ψ.val a = χ.val b := by
  have l : closure S ≤ (closure S).comap (MulAut.conj g).toMonoidHom :=
    (closure_le _).mpr fun a e => d a e
  exact pull (H := closure S) g (fun _ e => l e) χ

end QIso.Supplement.Index
