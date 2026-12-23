import Quasigroup.TransitiveBound

/-!
# One detecting element per simple factor

Fix L normal in G, mapping onto the chosen simple group. Take the
least normal subgroup of L still mapping onto that group. One element
with nontrivial image suffices to mark points. The proof has no
assumption that a quotient product splits in G.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
open Subgroup
namespace QIso.Overlap
open Diagonal
variable {G T : Type*} [Group G] [Group T] [IsSimpleGroup T]
  {f : G →* T} {L K : Subgroup G}

theorem least_normal [Finite G] (nonab : Nonabelian T) (onto : Function.Surjective f) :
    ∃ U : Subgroup G, U.Normal ∧ U.map f = ⊤ ∧
      ∀ N : Subgroup G, N.Normal → N.map f = ⊤ → U ≤ N := by
  letI : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  let C := {N : Subgroup G | N.Normal ∧ N.map f = ⊤}
  obtain ⟨U,⟨hu,he⟩,mini⟩ := (Set.toFinite C).exists_minimalFor id C
    ⟨⊤,inferInstance,Subgroup.map_top_of_surjective _ onto⟩
  refine ⟨U,hu,he,?_⟩
  intro N hn full
  have hi : U ⊓ N ∈ C :=
    ⟨inferInstance,Diagonal.intersection f U N (perfect nonab) he full⟩
  exact (show U ≤ U ⊓ N from mini hi inf_le_left).trans inf_le_right

theorem shared_image [L.Normal] (nonab : Nonabelian T)
    (onto : Function.Surjective (f.comp L.subtype)) (le : L ≤ K) (N : Subgroup K) [N.Normal]
    (visible : ¬ N ≤ (f.comp K.subtype).ker) :
    (N.comap (Subgroup.inclusion le)).map (f.comp L.subtype) = ⊤ := by
  let F := f.comp K.subtype
  have onto' : Function.Surjective F := by
    intro t
    obtain ⟨g,hg⟩ := onto t
    exact ⟨Subgroup.inclusion le g,hg⟩
  have hn : N.map F = ⊤ :=
    ((inferInstance : N.Normal).map F onto').eq_bot_or_eq_top.resolve_left
      (fun e => visible ((Subgroup.map_eq_bot_iff _).mp e))
  have hl : (L.subgroupOf K).map F = ⊤ := by
    apply top_unique
    intro t _
    obtain ⟨g,hg⟩ := onto t
    exact ⟨Subgroup.inclusion le g,g.property,hg⟩
  have hi := Diagonal.intersection F N (L.subgroupOf K) (perfect nonab) hn hl
  apply top_unique
  intro t _
  obtain ⟨g,hg,e⟩ := mem_map.mp
    (show t ∈ (N ⊓ L.subgroupOf K).map F by rw [hi]; trivial)
  exact ⟨⟨g.val,hg.2⟩,hg.1,e⟩

/-- If a normal kernel on any overgroup can move this coordinate,
the chosen element belongs to that kernel. -/
def Detects (L : Subgroup G) (f : G →* T) (g : G) :=
  g ∈ L ∧ f g ≠ 1 ∧
  ∀ (K : Subgroup G) (_ : L ≤ K) (N : Subgroup K), N.Normal →
    (¬ N ≤ (f.comp K.subtype).ker) → ∀ h : g ∈ K, (⟨g,h⟩ : K) ∈ N

theorem detector [Finite G] [L.Normal] (nonab : Nonabelian T)
    (onto : Function.Surjective (f.comp L.subtype)) : ∃ g, Detects L f g := by
  obtain ⟨U,_,full,mini⟩ := least_normal nonab onto
  obtain ⟨t,ne⟩ := exists_ne (1 : T)
  obtain ⟨g,hg,e⟩ := mem_map.mp
    (show t ∈ U.map (f.comp L.subtype) by rw [full]; trivial)
  refine ⟨g.val,g.property,fun h => ne (e.symm.trans h),?_⟩
  intro K le N hn visible _
  have h := shared_image nonab onto le N visible
  exact mini _ (hn.comap (Subgroup.inclusion le)) h hg

end QIso.Overlap
