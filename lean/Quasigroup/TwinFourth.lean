import Quasigroup.TwinCore
import Quasigroup.TwinProfile

/-! The fourth derived group of the original joint image works simultaneously for both coordinates. No generators for the intersection of the two inverse images are required. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Twins
open Subgroup Moving Signed Parabolic Parabolic.Side Detection Tensor
universe u v w t i j
variable {G : Type u} [Group G] {A : Type v} [Group A] {B : Type w} [Group B]
  {R : Subgroup A} {S : Subgroup B} {p : ℕ} [Fact p.Prime] {m n L k : ℕ}
  {X : Type t} [AddCommGroup X] [Module (ZMod p) X]
  {Y : Type j} [AddCommGroup Y] [Module (ZMod p) Y]

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 620000

variable {q : ℕ} {ρ : A →* AddAut X} {σ : B →* AddAut Y}

namespace Profile
variable (F : Profile.{v,t,i} p ρ m q k) (H : Profile.{w,j,i} p σ m q k)
  [Finite G] [Finite A] [Finite B] (T : Pair G A B)

open Separation
variable (l : derived (⊤ : Subgroup A) 3 = F.R) (r : derived (⊤ : Subgroup B) 3 = H.R)

def recoveredN (F : Profile p ρ m q k) := derived (⊤ : Subgroup A) 3 = F.R

omit [Finite A] in
theorem perfect_normal (F : Profile p ρ m q k) : Perfect F.R := by
  have p : Perfect (⊤ : Subgroup F.R) := F.quasi.perfect
  have e := p.image F.R.subtype
  rwa [←MonoidHom.range_eq_map,range_subtype] at e

omit [Finite G] [Finite A] in
include l in
theorem via (f : G →* A) (onto : Function.Surjective f) :
    (derived (⊤ : Subgroup G) 3).map f = F.R ∧
    (derived (⊤ : Subgroup G) 4).map f = F.R := by
  have a : (derived (⊤ : Subgroup G) 3).map f = F.R := by
    rw [Separation.projection,map_top_of_surjective _ onto,l]
  exact ⟨a,by rw [derived,map_commutator,a]; exact F.perfect_normal⟩

include l r in
omit [Finite G] [Finite A] [Finite B] in
theorem within : derived (⊤ : Subgroup G) 3 ≤ T.both F.R H.R :=
  le_inf (map_le_iff_le_comap.mp (F.via l T.x T.left).1.le)
    (map_le_iff_le_comap.mp (H.via r T.y T.right).1.le)

def fourthCore : (F.pair H T).Core (derived (⊤ : Subgroup G) 4) := by
  let U := T.both F.R H.R
  let Z := derived (⊤ : Subgroup G) 3
  let D := derived (⊤ : Subgroup G) 4
  have inc : Z ≤ U := F.within H T l r
  let i : D →* U := inclusion ((commutator_le_self Z).trans inc)
  refine ⟨i,inclusion_injective _,?_,?_,?_⟩
  · intro g
    have sub : D ≤ (⁅(⊤ : Subgroup U),⊤⁆ : Subgroup U).map U.subtype := by
      rw [map_commutator,← MonoidHom.range_eq_map,range_subtype]
      exact commutator_mono inc inc
    obtain ⟨y,b,t⟩ := mem_map.mp (sub g.property)
    exact (show y = i g from Subtype.ext t) ▸ b
  · intro x
    obtain ⟨g,b,t⟩ := mem_map.mp (show x.val ∈ D.map T.x from
      ((F.via l T.x T.left).2).symm ▸ x.property)
    exact ⟨⟨g,b⟩,Subtype.ext t⟩
  intro x
  obtain ⟨g,b,t⟩ := mem_map.mp (show x.val ∈ D.map T.y from
    ((H.via r T.y T.right).2).symm ▸ x.property)
  exact ⟨⟨g,b⟩,Subtype.ext t⟩

end Profile

end QIso.Twins
