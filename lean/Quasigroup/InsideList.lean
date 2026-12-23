import Quasigroup.StateImage

/-! Transfer finite generating lists into subgroups without extending the lists. -/
set_option autoImplicit false
namespace QIso.Short
universe u v
variable {G : Type u} [Group G] {N J : Subgroup G}

def internal (S : List G) : List (groupOf S) :=
  S.attach.map fun g => ⟨g.val,Subgroup.subset_closure g.property⟩

theorem internal_map (S : List G) : (internal S).map (groupOf S).subtype = S := by
  rw [internal,List.map_map]
  change S.attach.map Subtype.val = S
  simp

theorem internal_all (S : List G) : groupOf (internal S) = ⊤ := by
  apply top_unique
  intro g _
  have e := g.property
  have h : g.val ∈ (groupOf (internal S)).map (groupOf S).subtype := by
    rw [← Sims.project,internal_map]
    exact e
  obtain ⟨x,hx,he⟩ := h
  exact (show x = g from Subtype.ext he) ▸ hx

def inSub (h : N ≤ J) : N →* N.subgroupOf J where
  toFun n := ⟨⟨n.val,h n.property⟩,n.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem inSub_all (h : N ≤ J) (S : List N) (gen : groupOf S = ⊤) :
    groupOf (S.map (inSub h)) = ⊤ := by
  rw [Sims.project,gen]
  exact Subgroup.map_top_of_surjective _ fun n => ⟨⟨n.val.val,n.property⟩,rfl⟩

end QIso.Short
