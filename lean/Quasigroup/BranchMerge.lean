import Quasigroup.AffineBranches

/-! Retain one generating set and one difference for each additional
nonempty branch. This merge is specific to a common subgroup. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing.Patch
open Glue Short Schreier
universe u v
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M] [DistribMulAction G M]
  (P : Patch G M) (w : M) (H : Subgroup G)

def differences (u : G) (t : List (G × Set G)) := {x | x ∈ t.map fun z => u⁻¹*z.1}

def gather : List (G × Set G) → Reply G
  | [] => .no
  | (u,S)::t => .yes u (S ∪ differences u t)

variable (solve : ∀ v, (P.on H).Solution v) (L : List G) (all : Covers H L)
include all

theorem same_source {u : G} {S : Set G} {t : List (G × Set G)}
    (h : P.hits w H solve L = (u,S)::t) :
    Subgroup.closure (S ∪ differences u t) = P.homogeneous := by
  obtain ⟨hu,hS⟩ := P.valid w H solve (L := L) (g := u) (A := S) (by rw [h]; exact .head _)
  let J := Subgroup.closure (S ∪ differences u t)
  have inc : P.homogeneous ⊓ H ≤ J := hS ▸ Subgroup.closure_mono Set.subset_union_left
  have diff {r : G} {A : Set G} (m : (r,A) ∈ t) : u⁻¹*r ∈ J :=
    Subgroup.subset_closure (Or.inr (List.mem_map.mpr ⟨(r,A),m,rfl⟩))
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro x (hx | hx)
    · have s : x ∈ Subgroup.closure S := Subgroup.subset_closure hx
      rw [hS] at s
      exact s.1
    obtain ⟨⟨r,A⟩,hr,rfl⟩ := List.mem_map.mp hx
    have m : (r,A) ∈ P.hits w H solve L := by rw [h]; exact .tail _ hr
    exact (P.full_coset hu r).mp (P.valid w H solve m).1
  intro x hx
  have good : P.error (u*x) = w :=
    (P.full_coset hu _).mpr (mem_coset.mpr ⟨_,hx,rfl⟩)
  obtain ⟨r,A,m,k⟩ := P.cover w H solve all good
  rw [h] at m
  have d : u⁻¹*r ∈ J := by
    rcases List.mem_cons.mp m with e | e
    · rw [(Prod.mk.inj e).1,inv_mul_cancel]
      exact J.one_mem
    exact diff e
  simpa only [mul_assoc,mul_inv_cancel_left,inv_mul_cancel_left] using J.mul_mem d (inc k)

theorem gather_correct : (gather (P.hits w H solve L)).Correct (fun x => P.error x = w) := by
  cases h : P.hits w H solve L with
  | nil =>
    apply Reply.rejected.mpr
    rintro ⟨x,a⟩
    obtain ⟨_,_,m,_⟩ := P.cover w H solve all a
    rw [h] at m
    exact List.not_mem_nil m
  | cons head t =>
    obtain ⟨u,S⟩ := head
    have hu := (P.valid w H solve (L := L) (g := u) (A := S) (by rw [h]; exact .head _)).1
    intro x
    rw [gather,Reply.denotes,P.same_source w H solve L all h]
    exact P.full_coset hu x

def byCover (all : Covers H L) : P.Solution w :=
  ⟨_,P.gather_correct w H solve L all⟩

end QIso.Gluing.Patch
