import Quasigroup.AffineCalls
import Quasigroup.AffineBranches
import Quasigroup.PartialTransport

/-! Enumerate a transversal inside the live subgroup. The intersection
is returned as a short list in the fixed subgroup, with no normality needed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing.Calls
open Short Glue Schreier Tensor
universe u v
variable {G : Type u} [Group G] [Finite G] {H J : Subgroup G} {b : ℕ}
    {M : Type v} [AddCommGroup M] [DistribMulAction G M]

structure Split (H J : Subgroup G) (b : ℕ) where
  reps : List J
  few : reps.length ≤ b
  cover : ∀ g : J, ∃ t ∈ reps, (t⁻¹*g).val ∈ H
  keys : List H
  same : (groupOf keys).map H.subtype = H ⊓ J
  short : 2^keys.length ≤ Nat.card J

variable (H) (U : List J)

theorem relative (bound : H.index ≤ b) :
    Small (groupOf U) (H.subgroupOf J) b := by
  refine by_values (fun x : J => (x.val : G ⧸ H)) ((H.index_eq_card).ge.trans bound) ?_
  intro x _ y _ eq
  exact (QuotientGroup.eq (s := H) (a := y.val) (b := x.val)).mp eq.symm

def into (gen : groupOf U = H.subgroupOf J) : List H :=
  U.attach.map fun x => ⟨x.val.val,
    (show x.val ∈ H.subgroupOf J by rw [←gen]; exact Subgroup.subset_closure x.property)⟩

omit [Finite G] in
theorem flatten (gen : groupOf U = H.subgroupOf J) :
    (into H U gen).map H.subtype = U.map J.subtype := by
  rw [into,List.map_map]
  change U.attach.map (J.subtype ∘ Subtype.val) = _
  exact List.attach_map_val (l := U) (f := J.subtype)

omit [Finite G] in
theorem intersection (gen : groupOf U = H.subgroupOf J) :
    (groupOf (into H U gen)).map H.subtype = H ⊓ J := by
  rw [←Sims.project,flatten,Sims.project,gen,Subgroup.subgroupOf_map_subtype]

variable {test : G → Bool} (hit : ∀ g, test g = true ↔ g ∈ H)
    {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    (bound : H.index ≤ b)

def partition (gen : groupOf U = ⊤) : Split H J b := by
  let m := fun (x : J) (L : List J) => member x.val (L.map J.subtype)
  have yes : ∀ g L, m g L = true ↔ g ∈ groupOf L := Sims.member_subtype ok _
  let k := fun x : J => test x.val
  have t : ∀ x, k x = true ↔ x ∈ H.subgroupOf J := fun x => hit x.val
  let L := tour k U b
  have lim := relative H U bound
  obtain ⟨frame,done⟩ := closed t lim
  let W := select m (raw k U L)
  have eq : groupOf W = H.subgroupOf J :=
    (Short.generates yes _).trans (Schreier.generates t frame done (by rw [gen]; exact le_top))
  refine ⟨L,lim _ frame.inside frame.unique,Patch.covers_tour _ t gen lim,
    into H W eq,intersection H W eq,?_⟩
  rw [into,List.length_map,List.length_attach]
  exact trim yes _

end QIso.Gluing.Calls
