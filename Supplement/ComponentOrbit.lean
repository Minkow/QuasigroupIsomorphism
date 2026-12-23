import Quasigroup.SocleAut
import Supplement.CentralLift

/-!
# Components of a nonabelian minimal normal subgroup

The ambient group permutes the minimal normal subgroups of the section.
The proof uses normal closure in the ambient group, so that normality
inside the section is never mistaken for normality in the ambient group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index
open Subgroup Socle Diagonal Separation
universe v

def Component (G : Type v) [Group G] := {J : Subgroup G // Atom J}

namespace Component
variable {G F : Type v} [Group G] [Group F] {S : Subgroup F}

instance [Finite G] : Finite (Component G) := by
  letI : Finite (Subgroup G) := Finite.of_injective
    (fun K : Subgroup G => (K : Set G)) SetLike.coe_injective
  unfold Component
  infer_instance

def shift (i : Component G) (e : MulAut G) : Component G :=
  ⟨_,i.property.project e.toMonoidHom e.surjective
    (mt (map_eq_bot_iff_of_injective _ e.injective).mp i.property.nonzero)⟩

def transport (i : Component G) (e : MulAut G) : i.val ≃* (i.shift e).val :=
  i.val.equivMapOfInjective e.toMonoidHom e.injective

theorem commute {i j : Component G} (ne : i ≠ j)
    {x y : G} (hx : x ∈ i.val) (hy : y ∈ j.val) : x*y = y*x :=
  commute_of_normal_of_disjoint _ _ i.property.normal j.property.normal
    (i.property.disjoint_of_ne j.property (ne ∘ Subtype.ext)) _ _ hx hy

theorem nonempty [Finite F] (a : Atom S) : Nonempty (Component S) := by
  letI := S.nontrivial_iff_ne_bot.mpr a.nonzero
  obtain ⟨J,_,m⟩ := atom_inside (G := S) (A := ⊤) inferInstance top_ne_bot
  exact ⟨⟨J,m⟩⟩

def turn (a : Atom S) (g : F) : MulAut S :=
  letI := a.normal
  MulAut.conjNormal g

theorem turn_apply (a : Atom S) (g : F) (x : S) :
    (turn a g x).val = g*x.val*g⁻¹ := rfl

theorem orbit_top (a : Atom S) {J U : Subgroup S} (nz : J ≠ ⊥)
    (h : ∀ g : F, J.map (turn a g).toMonoidHom ≤ U) : U = ⊤ := by
  letI := a.normal
  let T := J.map S.subtype
  have nz' : T ≠ ⊥ := mt (map_eq_bot_iff_of_injective J S.subtype_injective).mp nz
  have n : normalClosure (T : Set F) ≠ ⊥ := by
    intro t
    exact nz' (eq_bot_iff.mpr (le_normalClosure.trans_eq t))
  have le : (T : Set F) ⊆ S := map_subtype_le J
  have span := a.minimal _ inferInstance (normalClosure_le_normal le) n
  have inc : normalClosure (T : Set F) ≤ U.map S.subtype := by
    apply (Subgroup.closure_le _).mpr
    intro y hy
    obtain ⟨t,ht,c⟩ := Group.mem_conjugatesOfSet_iff.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp ht
    obtain ⟨g,rfl⟩ := isConj_iff.mp c
    exact ⟨turn a g x,h g (mem_map_of_mem _ hx),rfl⟩
  apply top_unique
  apply (map_le_map_iff_of_injective S.subtype_injective).mp
  rw [←MonoidHom.range_eq_map,S.range_subtype]
  exact span.trans inc

theorem all_top (a : Atom S) (i : Component S) {U : Subgroup S}
    (h : ∀ j : Component S, j.val ≤ U) : U = ⊤ :=
  orbit_top a i.property.nonzero fun g => h (i.shift (turn a g))

theorem not_central (a : Atom S) (na : Nonabelian S) (i : Component S) :
    ¬ i.val ≤ center S := by
  intro h
  have eq : center S = ⊤ := orbit_top a i.property.nonzero fun g => by
    rw [←characteristic_iff_map_eq.mp (centerCharacteristic (G := S)) (turn a g)]
    exact map_mono h
  obtain ⟨x,y,d⟩ := na
  exact d (mem_center_iff.mp (show y ∈ center S by rw [eq]; trivial) x)

theorem conjugate (a : Atom S) (na : Nonabelian S) (i j : Component S) :
    ∃ g : F, i.shift (turn a g) = j := by
  by_contra! h
  have e : centralizer (j.val : Set S) = ⊤ := by
    apply orbit_top a i.property.nonzero
    intro g x hx
    exact mem_centralizer_iff.mpr fun _ hy => (commute (h g) hx hy).symm
  apply not_central a na j
  intro y hy
  apply mem_center_iff.mpr
  intro x
  exact (mem_centralizer_iff.mp
    (show x ∈ centralizer (j.val : Set S) by rw [e]; trivial) y hy).symm

theorem nonabelian (a : Atom S) (na : Nonabelian S) (i : Component S) :
    Nonabelian i.val := by
  by_contra h
  have e : centralizer (i.val : Set S) = ⊤ := by
    apply all_top a i
    intro j x hx
    apply mem_centralizer_iff.mpr
    intro y hy
    by_cases d : i = j
    · subst j
      exact congrArg Subtype.val
        (show (⟨y,hy⟩ : i.val) * (⟨x,hx⟩ : i.val) = (⟨x,hx⟩ : i.val) * (⟨y,hy⟩ : i.val)
          from by_contra fun ne => h ⟨_,_,ne⟩)
    exact commute d hy hx
  apply not_central a na i
  intro y hy
  apply mem_center_iff.mpr
  intro x
  exact (mem_centralizer_iff.mp
    (show x ∈ centralizer (i.val : Set S) by rw [e]; trivial) y hy).symm

end Component
end QIso.Supplement.Index
