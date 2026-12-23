import Quasigroup.TrivialKernel

/-! One corrected lift per quotient generator. Together with the
kernel of the restriction these generate the entire source group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing.Patch
open Glue
universe u v w r
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M] [DistribMulAction G M]
  {B : Type w} [Group B] (P : Patch G M) {π : G →* B}

theorem source_generators {u : G} {w : M} {S : Set G}
    (a : (Reply.yes u S).Correct (fun x => P.error x = w)) :
    Subgroup.closure S = P.homogeneous := by
  have h : P.error u = w := Reply.contains (P := fun x => P.error x = w) a
  ext x
  have t : P.error (u*x) = w ↔ u⁻¹*(u*x) ∈ Subgroup.closure S := a _
  rw [P.full_coset h] at t
  change u⁻¹*(u*x) ∈ P.homogeneous ↔ _ at t
  rwa [inv_mul_cancel_left,iff_comm] at t

abbrev Generators := {Y : Set G // Subgroup.closure Y = P.homogeneous}

def zeroGenerators (a : P.Solution 0) : P.Generators := by
  cases e : a.val with
  | no =>
    have h := (a.property 1).mp P.identity
    rw [e] at h
    exact h.elim
  | yes u S => exact ⟨S,P.source_generators (u := u) (w := 0) (e ▸ a.property)⟩

theorem kernel_set (N : Subgroup G) (Y : (P.on N).Generators) :
    Subgroup.closure (N.subtype '' Y.val) = P.homogeneous ⊓ N := by
  rw [← MonoidHom.map_closure,Y.property]
  ext x
  constructor
  · rintro ⟨n,hn,rfl⟩
    have h : (P.on N).error n = 0 := hn
    rw [P.on_value] at h
    exact ⟨h,n.property⟩
  rintro ⟨h,hx⟩
  refine ⟨⟨x,hx⟩,?_,rfl⟩
  change (P.on N).error _ = 0
  rw [P.on_value]
  exact h


namespace Quiet
variable (q : Quiet π M)

variable {u : B} {S : Set B} {w : M}
  (h : Reduction.Success (P := P) (π := π) (D := q.image P) w u S)

include h in
theorem projects_onto : Subgroup.closure S = P.homogeneous.map π := by
  ext b
  rw [q.exactImage P,← (q.reduce P).source h,(q.reduce P).lifts]

def adjust (f : q.Section P) (b : ↥S) : G :=
  q.correct P f ((q.reduce P).raise b.val) 0 (by
    rw [sub_zero,← q.exactImage P,← q.projects_onto P h]
    exact Subgroup.subset_closure b.property)

theorem adjusted (f : q.Section P) (b : ↥S) :
    π (q.adjust P h f b) = b.val ∧ P.error (q.adjust P h f b) = 0 := by
  unfold adjust
  exact ⟨(q.projects P _ _ _ _).trans ((q.reduce P).lifts _),q.hits P _ _ _ _⟩

theorem recovered (f : q.Section P) (Y : (P.on π.ker).Generators) :
    Subgroup.closure (Set.range (q.adjust P h f) ∪ π.ker.subtype '' Y.val) = P.homogeneous := by
  refine generate_lifts π _ _ _ ?_ ?_ (P.kernel_set π.ker Y)
  · rintro _ ⟨b,rfl⟩
    exact (q.adjusted P h f b).2
  have e : π '' Set.range (q.adjust P h f) = S := by
    ext b
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      rw [(q.adjusted P h f y).1]
      exact y.property
    intro hb
    exact ⟨_,⟨⟨b,hb⟩,rfl⟩,(q.adjusted P h f ⟨b,hb⟩).1⟩
  rw [e,q.projects_onto P h]

def solve (f : q.Section P) (Y : (P.on π.ker).Generators)
    (a : (q.reduce P).Output w) : P.Solution w := by
  refine (q.reduce P).finish w a ?_
  intro b S ok
  let g := (q.reduce P).raise b
  let k := (q.reduce P).at_representative ok
  refine ⟨.yes (q.correct P f g w k)
    (Set.range (q.adjust P ok f) ∪ π.ker.subtype '' Y.val),?_⟩
  intro x
  rw [Reply.denotes,q.recovered P ok f Y]
  exact P.full_coset (q.hits P f g w k) x

end Quiet
end QIso.Gluing.Patch
