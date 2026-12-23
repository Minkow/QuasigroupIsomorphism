import Quasigroup.CutPlan
import Quasigroup.LayerBoard
import Quasigroup.QueryPlan

/-! A single table of representatives and one generator list for a possibly nonnormal cut. Both are constructed from the original generators and membership tests. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Isolation
open Subgroup Short Schreier Glue Shifts
universe u v w z
variable {G : Type u} [Group G] {W : Type u} [Group W] {π : G →* W}
    {H U : Subgroup G} {p l a b : ℕ}
variable {S : List G} {test : G → Bool} {member : G → List G → Bool}

structure Tour (H : Subgroup G) (b : ℕ) where
  reps : List G
  few : reps.length ≤ b
  cover : Gluing.Patch.Covers H reps
  keys : List H
  all : groupOf keys = ⊤
  short : 2^keys.length ≤ Nat.card G

def asKeys (e : groupOf S = H) : List H :=
  S.attach.map fun x => ⟨x.val,e ▸ (show x.val ∈ groupOf S from Subgroup.subset_closure x.property)⟩

theorem all_keys (e : groupOf S = H) : groupOf (asKeys e) = ⊤ := by
  have t : (asKeys e).map H.subtype = S := by
    rw [asKeys,List.map_map]
    change S.attach.map Subtype.val = S
    simp
  apply Subgroup.map_injective H.subtype_injective
  rw [←Sims.project,t,e,←MonoidHom.range_eq_map,range_subtype]

def traverse [Finite G] (gen : groupOf S = ⊤) (ok : ∀ g, test g = true ↔ g ∈ H)
    (yes : ∀ g L, member g L = true ↔ g ∈ groupOf L) (bound : H.index ≤ b) : Tour H b := by
  have lim : Schreier.Small (groupOf S) H b := by
    refine by_values (fun x => (x : G ⧸ H)) (H.index_eq_card.ge.trans bound) ?_
    intro x _ y _ k
    exact (QuotientGroup.eq (s := H) (a := y) (b := x)).mp k.symm
  obtain ⟨f,d⟩ := Schreier.closed ok lim
  let T := tour test S b
  let U := select member (raw test S T)
  have e : groupOf U = H :=
    (Short.generates yes _).trans (Schreier.generates ok f d (by rw [gen]; exact le_top))
  refine ⟨T,lim _ f.inside f.unique,Gluing.Patch.covers_tour _ ok gen lim,asKeys e,all_keys e,?_⟩
  rw [asKeys,List.length_map,List.length_attach]
  exact Schreier.trim yes _

end QIso.Isolation

