import Quasigroup.ShiftGenerators

/-! From generators of the zero set of the residual cocycle
to generators on the source, with one boundary solve per generator. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active
open Gluing
universe u v w t s
variable {I : Type u} {J : Type w} {strip : J → Finset I} {p : ℕ} [Fact p.Prime]
    {G : Type t} [Group G] {B : Type s} [Group B] {π : G →* B}
    {E : I → Type v} [∀ i, AddCommGroup (E i)] [∀ i, Module (ZMod p) (E i)]
    {N : Kernel E π} {L : Rows (ZMod p) E strip}

open Module
namespace Laws
variable (U : Laws N L) (S : Slots N p) [DecidableEq I] [DecidableEq J] (a : ℕ)

def zeros : Subgroup (U.answer S a) :=
  (U.exactGroup.map π).comap (U.answer S a).subtype

theorem zero_value (b : U.answer S a) : b ∈ U.zeros S a ↔ U.value S a b = 0 := by
  letI := U.act
  have h := U.layer.solves (U.choose S a b) 0
  simp only [U.patch_err,U.chosen,map_zero] at h
  rw [Subtype.ext_iff,U.value_at S a b (U.chosen S a b)]
  change b.val ∈ U.exactGroup.map π ↔
    (Image L).mkQ (U.err (U.choose S a b)) = 0
  rw [← h,Subgroup.mem_map]
  exact exists_congr fun g => by rw [U.mem_exact,and_comm]

theorem zero_image : (U.zeros S a).map (U.answer S a).subtype = U.exactGroup.map π := by
  apply Subgroup.map_comap_eq_self
  rw [Subgroup.range_subtype]
  rintro _ ⟨g,hg,rfl⟩
  rw [U.member,(U.mem_exact g).mp hg]
  exact (Clear L a).zero_mem

theorem solve_zero (b : U.answer S a) (h : U.value S a b = 0) :
    ∃ x, L.boundary x = U.err (U.choose S a b) ∧
      N.shift x * U.choose S a b ∈ U.exactGroup ∧ π (N.shift x * U.choose S a b) = b.val := by
  have e : (Image L).mkQ (U.err (U.choose S a b)) = 0 :=
    congrArg (fun u : Rest L a => u.val) h
  obtain ⟨x,hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp e
  refine ⟨x,hx,?_,by rw [map_mul,N.projected,one_mul,U.chosen]⟩
  rw [U.mem_exact,U.law,U.minus,U.active,LinearMap.id_apply,hx,neg_add_cancel]

theorem recover (Y : Set (U.answer S a)) (gen : Subgroup.closure Y = U.zeros S a)
    (X : Set (Space E)) (spans : Submodule.span (ZMod p) X = LinearMap.ker L.boundary) :
    ∃ f : ↥Y → Space E, (∀ i, L.boundary (f i) = U.err (U.choose S a i.val)) ∧
      Subgroup.closure (Set.range (fun i : ↥Y => N.shift (f i) * U.choose S a i.val)
        ∪ N.shift '' X) = U.exactGroup := by
  have ok (i : ↥Y) : U.value S a i.val = 0 :=
    (U.zero_value S a i.val).mp (by rw [← gen]; exact Subgroup.subset_closure i.property)
  choose f eq hom base using fun i : ↥Y => U.solve_zero S a i.val (ok i)
  refine ⟨f,eq,U.generators _ ?_ ?_ X spans⟩
  · rintro g ⟨i,rfl⟩
    exact (U.all _).mpr ((U.mem_exact _).mp (hom i))
  have image : π '' Set.range (fun i : ↥Y => N.shift (f i)*U.choose S a i.val) =
      (U.answer S a).subtype '' Y := by
    apply Set.Subset.antisymm
    · rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i.val,i.property,(base i).symm⟩
    rintro _ ⟨b,hb,rfl⟩
    exact ⟨_,⟨⟨b,hb⟩,rfl⟩,base ⟨b,hb⟩⟩
  rw [image,← MonoidHom.map_closure,gen,U.zero_image]

end Laws
end QIso.Glue.Active
