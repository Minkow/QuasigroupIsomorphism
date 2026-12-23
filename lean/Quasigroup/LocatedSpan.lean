import Quasigroup.LocatedOrbits

/-! Generation and gain commute with passage from the currently located table to the original input. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}
  [Fintype α] [Fintype β] [Fintype γ]
  {P : Table α} {Q : Table β} {R : Table γ}
  {H : Stage P} {K : Stage Q} {M : Stage R}

namespace Inclusion
variable (J : Inclusion H K)

omit [Fintype α] in
theorem generators (A : Finset H.Orbits) :
    J.i '' {x | H.index x = H.root ∨ H.index x ∈ A} =
      {y | K.index y = K.root ∨ K.index y ∈ A.image J.name} := by
  ext y
  constructor
  · rintro ⟨x,t,rfl⟩
    rw [Set.mem_setOf_eq,← J.at_name,← J.root]
    exact t.imp (congrArg J.name) (mem_image_of_mem _)
  intro t
  rcases t with u|u
  · obtain ⟨x,m,v⟩ := J.lift (i := H.root) (J.root.trans u.symm)
    exact ⟨x,Or.inl v,m⟩
  obtain ⟨i,f,w⟩ := mem_image.mp u
  obtain ⟨x,m,v⟩ := J.lift w
  exact ⟨x,Or.inr (v.symm ▸ f),m⟩

theorem spread (A : Finset H.Orbits) :
    J.i '' (↑(H.spanned A) : Set α) = ↑(K.spanned (A.image J.name)) := by
  have l : (↑(H.spanned A) : Set α) =
      P.gen {x | H.index x = H.root ∨ H.index x ∈ A} := Set.ext fun _ => H.member
  rw [l,J.generate,J.generators]
  exact Set.ext fun _ => K.member.symm

theorem gain (A : Finset H.Orbits) :
    K.gain (A.image J.name) = H.gain A := by
  unfold Stage.gain
  rw [← Set.ncard_coe_finset,← J.spread,Set.ncard_image_of_injOn J.i.injective.injOn,
    Set.ncard_coe_finset,J.size]

theorem circumscribed (A : Finset H.Orbits) :
    (↑(K.spanned (A.image J.name)) : Set β) ⊆ Set.range J.i :=
  (J.spread A).symm.subset.trans (Set.image_subset_range _ _)

def trans (V : Inclusion K M) : Inclusion H M where
  i := J.i.trans V.i
  prod a b := by simp [J.prod,V.prod]
  old := by
    change (V.i ∘ J.i) '' (↑H.S : Set α) = _
    rw [Set.image_comp,J.old,V.old]

omit [Fintype α] [Fintype β] [Fintype γ] in
theorem trans_name (V : Inclusion K M) (x : H.Orbits) :
    (J.trans V).name x = V.name (J.name x) := by
  obtain ⟨a,rfl⟩ := H.onto x
  rfl

end Inclusion

end QIso.Geometry

