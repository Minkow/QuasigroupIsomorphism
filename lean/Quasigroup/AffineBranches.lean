import Quasigroup.AffineRecovery
import Quasigroup.SmallIntersection
import Quasigroup.ReplySize

/-! Branching over a subgroup, with no normality requirement.
All successful cosets have the same source subgroup. We will keep
a single copy of its generating set. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing.Patch
open Glue Short Schreier
universe u v
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M] [DistribMulAction G M]
  (P : Patch G M) (w : M) (H : Subgroup G)

def Covers (H : Subgroup G) (L : List G) := ∀ g, ∃ t ∈ L, t⁻¹*g ∈ H

theorem covers_tour {S : List G} {b : ℕ} {test : G → Bool} (ok : ∀ g, test g = true ↔ g ∈ H)
    (gen : groupOf S = ⊤) (lim : Small (groupOf S) H b) :
    Covers H (tour test S b) := by
  obtain ⟨f,d⟩ := closed ok lim
  intro g
  obtain ⟨t,ht,h⟩ := factor ok f d (show g ∈ groupOf S by rw [gen]; exact Subgroup.mem_top _)
  exact ⟨_,ht,raw_le ok d h⟩

theorem normalized (t : G) (x : H) :
    P.error (t*x.val) = w ↔ (P.on H).error x = P.reset t w := by
  rw [P.on_value,← sub_eq_zero,P.reset_identity,smul_eq_zero_iff_eq,sub_eq_zero]

def branch (solve : ∀ v, (P.on H).Solution v) (t : G) : Option (G × Set G) :=
  match (solve (P.reset t w)).val with
  | .no => none
  | .yes r S => some (t*r.val,H.subtype '' S)

variable (solve : ∀ v, (P.on H).Solution v) {L : List G}

theorem branch_correct (t : G) {g : G} {A : Set G} (h : P.branch w H solve t = some (g,A)) :
    P.error g = w ∧ t⁻¹*g ∈ H ∧ Subgroup.closure A = P.homogeneous ⊓ H := by
  have c := (solve (P.reset t w)).property
  unfold branch at h
  cases e : (solve (P.reset t w)).val with
  | no => rw [e] at h; contradiction
  | yes r S =>
    rw [e] at c h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    have b := Reply.contains c
    exact ⟨(P.normalized w H t r).mpr b,by rw [inv_mul_cancel_left]; exact r.property,
      P.kernel_set H ⟨S,(P.on H).source_generators c⟩⟩

def hits (L : List G) := L.filterMap (P.branch w H solve)

theorem valid {g : G} {A : Set G} (h : (g,A) ∈ P.hits w H solve L) :
    P.error g = w ∧ Subgroup.closure A = P.homogeneous ⊓ H := by
  obtain ⟨t,_,a⟩ := List.mem_filterMap.mp h
  have k := P.branch_correct w H solve t a
  exact ⟨k.1,k.2.2⟩

theorem cover (all : Covers H L) {g : G} (ok : P.error g = w) :
    ∃ r A, (r,A) ∈ P.hits w H solve L ∧ r⁻¹*g ∈ P.homogeneous ⊓ H := by
  obtain ⟨t,ht,hx⟩ := all g
  let x : H := ⟨_,hx⟩
  have c := (solve (P.reset t w)).property
  have k := (c x).mp ((P.normalized w H t x).mp (by simpa only [x,mul_inv_cancel_left] using ok))
  cases e : (solve (P.reset t w)).val with
  | no => rw [e] at k; exact k.elim
  | yes r S =>
    have m : (t*r.val,H.subtype '' S) ∈ P.hits w H solve L :=
      List.mem_filterMap.mpr ⟨t,ht,by rw [branch,e]⟩
    obtain ⟨a,_⟩ := P.valid w H solve m
    refine ⟨_,_,m,(P.full_coset a g).mp ok,?_⟩
    rw [mul_inv_rev,mul_assoc]
    exact H.mul_mem (H.inv_mem r.property) hx

end QIso.Gluing.Patch
