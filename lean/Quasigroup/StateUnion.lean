import Quasigroup.CosetQuery

/-! Merge arbitrary successful cosets when their union is known
to be one coset. Use their generators and representative differences.
No closure computation or membership test is part of the merge. -/
set_option autoImplicit false
namespace QIso.Records
open Short Schreier Glue
universe u v w
variable {G : Type u} [Group G]

theorem matches_iff (F : Goal G) (s : State G) :
    F.Matches s ↔ (reply s).Correct F.accepts := by
  refine ⟨finish,fun a => ?_⟩
  match s with
  | none => exact Reply.rejected.mp a
  | some (r,S) =>
    have h : F.accepts r := Reply.contains a
    refine ⟨h,?_⟩
    ext g
    have w := (a (r*g)).symm.trans (F.cosets r h (r*g))
    change r⁻¹*(r*g) ∈ groupOf S ↔ _ at w
    rwa [inv_mul_cancel_left] at w

def gen (r : G) (t : List (G × List G)) : List G :=
  t.flatMap (fun p => r⁻¹*p.1 :: p.2)

def join (L : List (State G)) : State G :=
  match L.filterMap id with
  | [] => none
  | (u,S)::t => some (u,S ++ gen u t)

theorem represented (L : List (State G)) (g : G) :
    (∃ s ∈ L, (reply s).denotes g) ↔
    ∃ a : G × List G, a ∈ L.filterMap id ∧ a.1⁻¹*g ∈ groupOf a.2 := by
  constructor
  · rintro ⟨s,m,h⟩
    match s with
    | none => exact False.elim h
    | some (a,S) => exact ⟨(a,S),List.mem_filterMap.mpr ⟨_,m,rfl⟩,h⟩
  rintro ⟨⟨a,S⟩,m,h⟩
  obtain ⟨s,i,e⟩ := List.mem_filterMap.mp m
  change s = _ at e
  exact ⟨s,i,e.symm ▸ h⟩

theorem union_correct (F : Goal G) (L : List (State G))
    (cover : ∀ g, F.accepts g ↔ ∃ s ∈ L, (reply s).denotes g) :
    (reply (join L)).Correct F.accepts := by
  refine (matches_iff _ _).mp ?_
  have h := fun g => (cover g).trans (represented L g)
  unfold join
  cases e : L.filterMap id with
  | nil =>
    rintro ⟨g,hg⟩
    obtain ⟨a,m,_⟩ := (h g).mp hg
    rw [e] at m
    exact List.not_mem_nil m
  | cons a t =>
    obtain ⟨u,S⟩ := a
    simp only [e] at h
    have whole (r : G) (R : List G) (m : (r,R) ∈ (u,S)::t)
        (g : G) (hg : g ∈ groupOf R) : F.accepts (r*g) :=
      (h _).mpr ⟨(r,R),m,by simpa only [inv_mul_cancel_left]⟩
    have hit (r : G) (R : List G) (m : (r,R) ∈ (u,S)::t) : F.accepts r :=
      by simpa only [mul_one] using whole r R m 1 (Subgroup.one_mem _)
    have subgroup (r : G) (R : List G) (m : (r,R) ∈ (u,S)::t) :
        groupOf R ≤ F.source := fun g hg => by
      simpa only [inv_mul_cancel_left] using (F.cosets r (hit r R m) _).mp (whole r R m _ hg)
    have hu := hit u S (.head _)
    refine ⟨hu,le_antisymm ?_ ?_⟩
    · apply (Subgroup.closure_le _).mpr
      intro g hg
      rcases List.mem_append.mp hg with m|m
      · exact subgroup u S (.head _) (Subgroup.subset_closure m)
      obtain ⟨⟨r,R⟩,k,hg⟩ := List.mem_flatMap.mp m
      rcases List.mem_cons.mp hg with rfl|a
      · exact (F.cosets u hu _).mp (hit r R (.tail _ k))
      exact subgroup r R (.tail _ k) (Subgroup.subset_closure a)
    intro g hg
    have good : F.accepts (u*g) := (F.cosets u hu _).mpr (by rwa [inv_mul_cancel_left])
    obtain ⟨⟨r,R⟩,m,hg⟩ := (h _).mp good
    change r⁻¹*(u*g) ∈ groupOf R at hg
    rcases List.mem_cons.mp m with e | k
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      rw [inv_mul_cancel_left] at hg
      exact (Subgroup.closure_mono (fun _ m => List.mem_append_left _ m)) hg
    let A := groupOf (S ++ gen u t)
    have inc (x : G) (hx : x ∈ u⁻¹*r::R) : x ∈ S ++ gen u t :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨(r,R),k,hx⟩)
    have sub : groupOf R ≤ A := Subgroup.closure_mono (fun _ m => inc _ (.tail _ m))
    have d : u⁻¹*r ∈ A := Subgroup.subset_closure (inc _ (.head _))
    simpa only [mul_assoc,mul_inv_cancel_left,inv_mul_cancel_left] using A.mul_mem d (sub hg)

end QIso.Records
