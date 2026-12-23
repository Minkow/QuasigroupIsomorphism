import Quasigroup.AffineQuotient

/-! An arbitrary right inverse can be used for both representative and
generator lifts. No consistency of the transversal is required. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing.Patch.Quiet
open Glue
universe u v w r
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M] [DistribMulAction G M]
  {B : Type w} [Group B] (P : Patch G M) {π : G →* B}
  (q : Quiet π M) (back : B → G) (right : Function.RightInverse back π)

variable {u : B} {S : Set B} {w : M}
  (h : Reduction.Success (P := P) (π := π) (D := q.image P) w u S)
  (f : q.Section P) (Y : (P.on π.ker).Generators)

include right in
theorem from_source (b : B) : letI := (q.reduce P).act
    (q.reduce P).descend.error b = (QuotientAddGroup.mk' (q.image P)) (P.error (back b)) := by
  letI := (q.reduce P).act
  simpa only [right b] using (q.reduce P).down (back b)

def takeLift (b : ↥S) :=
  q.correct P f (back b.val) 0 (by
    rw [sub_zero,←(q.reduce P).source h,right b.val]
    exact Subgroup.subset_closure b.property)

theorem takeLift_ok (b : ↥S) : π (takeLift P q back right h f b) = b.val ∧
    P.error (takeLift P q back right h f b) = 0 := by
  unfold takeLift
  exact ⟨(q.projects P _ _ _ _).trans (right _),q.hits P _ _ _ _⟩

theorem all_lifts :
    Subgroup.closure (Set.range (takeLift P q back right h f) ∪ π.ker.subtype '' Y.val) =
      P.homogeneous := by
  refine generate_lifts π _ _ _ ?_ ?_ (P.kernel_set π.ker Y)
  · rintro _ ⟨b,rfl⟩
    exact (takeLift_ok P q back right h f b).2
  have e : π '' Set.range (takeLift P q back right h f) = S := by
    ext b
    constructor
    · rintro ⟨_,⟨z,rfl⟩,rfl⟩
      rw [(takeLift_ok P q back right h f z).1]
      exact z.property
    intro m
    exact ⟨_,⟨⟨b,m⟩,rfl⟩,(takeLift_ok P q back right h f ⟨b,m⟩).1⟩
  rw [e,q.projects_onto P h]

def byTable (a : (q.reduce P).Output w) : P.Solution w := by
  refine (q.reduce P).finish w a ?_
  intro b R ok
  have k : P.error (back b) - w ∈ q.image P := by
    rw [ok,right b]
    exact mem_coset.mpr ⟨1,Subgroup.one_mem _,mul_one _⟩
  refine ⟨.yes (q.correct P f (back b) w k)
    (Set.range (takeLift P q back right ok f) ∪ π.ker.subtype '' Y.val),?_⟩
  intro x
  rw [Reply.denotes,all_lifts P q back right ok f Y]
  exact P.full_coset (q.hits P f _ _ k) x

theorem byTable_size [Finite G] (a : (q.reduce P).Output w) :
    (byTable P q back right f Y a).val.number ≤ a.val.number + Y.val.ncard := by
  letI : Finite B := Finite.of_surjective π q.onto
  rcases a with ⟨_|⟨b,R⟩,ha⟩
  · exact Nat.zero_le _
  exact lift_size (π := π) (S := R) (takeLift P q back right
    ((q.reduce P).read (a := ⟨.yes b R,ha⟩) rfl) f) Y.val

end QIso.Gluing.Patch.Quiet
