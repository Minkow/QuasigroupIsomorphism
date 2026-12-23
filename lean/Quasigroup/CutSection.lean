import Quasigroup.CutStabilizer
import Quasigroup.IsolationKernel

/-! Subquotients with soluble kernels compose. Their price is the subgroup index, regardless of the orders of the intermediate quotients. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cut
open Subgroup Factors Separation Moving
universe u v w z
variable {G : Type u} [Group G] {W : Type v} [Group W] {f : G →* W}
  {H U V : Subgroup G} {m n : ℕ}

variable {A : Type w} [Group A] {B : Type z} [Group B]

structure Section (G : Type u) [Group G] (W : Type v) [Group W] where
  domain : Subgroup G
  map : domain →* W
  onto : Function.Surjective map
  small : IsSolvable map.ker

namespace Section

def restrict (H : Subgroup G) : Section G H :=
  ⟨H,MonoidHom.id _,Function.surjective_id,by rw [MonoidHom.ker_id]; infer_instance⟩

def reduce (f : G →* W) (e : Function.Surjective f) (s : IsSolvable f.ker) :
    Section G W where
  domain := ⊤
  map := f.comp (⊤ : Subgroup G).subtype
  onto := by
    intro w
    obtain ⟨x,h⟩ := e w
    exact ⟨⟨x,mem_top _⟩,h⟩
  small := by
    let L := (f.comp (⊤ : Subgroup G).subtype).ker
    let g := ((⊤ : Subgroup G).subtype.comp L.subtype).codRestrict f.ker (fun x => x.property)
    exact solvable_of_solvable_injective (f := g) (fun _ _ h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : f.ker => z.val) h)))

variable (P : Section G W) (Q : Section W A)
def meet := (Q.domain.comap P.map).map P.domain.subtype

theorem below : P.meet Q ≤ P.domain := map_subtype_le _

theorem read {x : G} (h : x ∈ P.meet Q) :
    P.map ⟨x,P.below Q h⟩ ∈ Q.domain := by
  obtain ⟨z,k,rfl⟩ := mem_map.mp h
  exact k

def down : P.meet Q →* Q.domain :=
  (P.map.comp (inclusion (P.below Q))).codRestrict Q.domain (fun x => P.read Q x.property)

theorem sur : Function.Surjective (P.down Q) := by
  intro x
  obtain ⟨g,h⟩ := P.onto x
  have a : g ∈ Q.domain.comap P.map := by
    rw [mem_comap,h]
    exact x.property
  exact ⟨⟨g.val,g,a,rfl⟩,Subtype.ext h⟩

theorem charge : (P.meet Q).index = Q.domain.index * P.domain.index := by
  have v : (P.meet Q).subgroupOf P.domain = Q.domain.comap P.map := by
    apply Subgroup.map_injective P.domain.subtype_injective
    rw [map_subgroupOf_eq_of_le (P.below Q)]
    rfl
  rw [←relIndex_mul_index (P.below Q),relIndex,v,index_comap_of_surjective _ P.onto]

end Section

end QIso.Cut

