import Supplement.Alternating.Pairs

/-!
# Subgroups generated on a specified set of letters

We control the projection before discussing its kernel. Normality here
is relative to the alternating group on the indicated subset.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Alternating.Block
open Equiv Finset Subgroup Separation
universe v
variable {G I D : Type v} [Group G] [Fintype I] [Field D]
  {σ : G →* Perm I} (B : Block σ D)
  {S T : Finset I} {x : G}

def gens (S : Finset I) : Set G := {x | ∃ g, B.letters g ⊆ S ∧ B.elt g = x}

def onSet (S : Finset I) : Subgroup G := Subgroup.closure (B.gens S)

theorem member {a : G} (s : B.letters a ⊆ S) : B.elt a ∈ B.onSet S :=
  Subgroup.subset_closure (show B.elt a ∈ B.gens S from ⟨a,s,rfl⟩)

theorem mono (l : S ⊆ T) : B.onSet S ≤ B.onSet T := by
  apply Subgroup.closure_mono
  rintro _ ⟨g,u,rfl⟩
  exact ⟨g,u.trans l,rfl⟩

theorem support (m : x ∈ B.onSet S) : (σ x).support ⊆ S := by
  change x ∈ Subgroup.closure (B.gens S) at m
  induction m using Subgroup.closure_induction with
  | mem _ h =>
    obtain ⟨g,u,rfl⟩ := h
    exact (B.supported B.small g).trans u
  | one => simp
  | mul a b _ _ u w =>
    rw [map_mul]
    exact (Perm.support_mul_le _ _).trans (sup_le u w)
  | inv a _ u => rwa [map_inv,Perm.support_inv]

theorem stable {g : G} (s : (σ g).support ⊆ S) (m : x ∈ B.onSet S) :
    MulAut.conj g x ∈ B.onSet S := by
  change x ∈ Subgroup.closure (B.gens S) at m
  induction m using Subgroup.closure_induction with
  | mem _ h =>
    obtain ⟨a,u,rfl⟩ := h
    rw [←B.left]
    apply B.member
    rw [B.moved]
    intro j hj
    obtain ⟨i,q,rfl⟩ := mem_image.mp hj
    by_cases e : σ g i = i
    · rw [e]
      exact u q
    exact s (Perm.apply_mem_support.mpr (Perm.mem_support.mpr e))
  | one => rw [map_one]; exact (B.onSet S).one_mem
  | mul _ _ _ _ u w => rw [map_mul]; exact (B.onSet S).mul_mem u w
  | inv _ _ u => rw [map_inv]; exact (B.onSet S).inv_mem u

local instance (priority := high) subtypeCount (S : Finset I) : Fintype ↥S :=
  Subtype.fintype (fun x => x ∈ S)

theorem full (h : Cover σ) (large : 84 ≤ Fintype.card I) (size : 7 ≤ S.card)
    (s : (σ x).support ⊆ S) : ∃ y ∈ B.onSet S, σ y = σ x := by
  let f := (alternatingGroup I).subtype.comp (Factors.includeAlt S)
  let L := ((B.onSet S).map σ).comap f
  have image (u : G) : σ u ∈ alternatingGroup I := by rw [←h.onto]; exact ⟨u,rfl⟩
  have pre (u : G) (z : (σ u).support ⊆ S) : ∃ l, f l = σ u := by
    obtain ⟨l,e⟩ := Factors.supported ⟨_,image u⟩ S z
    exact ⟨l,congrArg Subtype.val e⟩
  have n : L.Normal := by
    constructor
    intro a m b
    obtain ⟨g,t⟩ : ∃ g, σ g = f b := by
      have e : f b ∈ σ.range := by rw [h.onto]; exact (Factors.includeAlt S b).property
      exact e
    have z : (σ g).support ⊆ S := by rw [t]; exact inside b.val
    obtain ⟨u,e,k⟩ := Subgroup.mem_map.mp (mem_comap.mp m)
    refine mem_comap.mpr (Subgroup.mem_map.mpr ⟨_,B.stable z e,?_⟩)
    rw [MulAut.conj_apply,map_mul,map_mul,map_inv,t,k,map_mul,map_mul,map_inv]
  letI := Factors.alt_simple (α := ↥S) (by simp; omega)
  have top : L = ⊤ := by
    apply n.eq_bot_or_eq_top.resolve_left
    intro bot
    obtain ⟨g,m⟩ := B.position h large size
    obtain ⟨l,e⟩ := pre _ (B.support (B.member m))
    have ml : l ∈ L := mem_comap.mpr (Subgroup.mem_map.mpr ⟨_,B.member m,e.symm⟩)
    rw [bot,mem_bot] at ml
    exact B.nontrivial _ (e.symm.trans (ml ▸ map_one f))
  obtain ⟨l,e⟩ := pre x s
  have m : f l ∈ (B.onSet S).map σ := mem_comap.mp (show l ∈ L by rw [top]; trivial)
  rw [e] at m
  exact Subgroup.mem_map.mp m

theorem all (h : Cover σ) (large : 84 ≤ Fintype.card I) (q : Moving.Quasi G) :
    B.onSet univ = ⊤ := by
  apply top_unique
  rw [←show ⁅(⊤ : Subgroup G),⊤⁆ = ⊤ from q.perfect]
  apply commutator_le.mpr
  intro a _ b _
  have n : 7 ≤ (univ : Finset I).card := by rw [card_univ]; omega
  obtain ⟨u,m,e⟩ := B.full h large n (subset_univ (σ a).support)
  obtain ⟨w,l,t⟩ := B.full h large n (subset_univ (σ b).support)
  have c := Extension.central_iff.mpr h.central
  rw [Extension.same_left c e.symm,Extension.same_right c t.symm]
  exact commutator_le_self _ (commutator_mem_commutator m l)

end QIso.Supplement.Alternating.Block
