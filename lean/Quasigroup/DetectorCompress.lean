import Quasigroup.DetectorThrough

/-! A simple section of a Hom space already comes from a single simple section of the codomain. The proof uses two minimal choices and one maximal cut. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Detector
open Gluing Tensor AxisSteps
universe u v w t i j
variable {H : Type u} [Group H]
    {V : Type v} [AddCommGroup V] [DistribMulAction H V]
    {X : Type w} [AddCommGroup X] [DistribMulAction H X]
    {W : Type t} [AddCommGroup W] [DistribMulAction H W]
    {R : Section H V X} {D E : AddSubgroup V} {B : AddSubgroup W}
set_option maxHeartbeats 720000

variable {A : Type i} [AddCommGroup A] [DistribMulAction H A] {p : ℕ} [Fact p.Prime]

attribute [local instance high] both mapsSMul
variable {M : AddSubgroup (A →+ V)} {L : Section H (A →+ V) X}

theorem Carrier.nonzero (d : Carrier L M) [Nontrivial X] : ¬M ≤ maps A (⊥ : AddSubgroup V) := by
  intro m
  obtain ⟨y,k⟩ := exists_ne (0 : X)
  obtain ⟨f,hf,r⟩ := d.full y
  have e : f = 0 := DFunLike.ext _ _ (fun x => AddSubgroup.mem_bot.mp (m hf x))
  subst f; exact k (L.unique r L.zero)

omit [DistribMulAction H A] in
theorem focus [Finite V] (i : InvariantUnder H E) (inc : M ≤ maps A E)
    (z : ¬M ≤ maps A (⊥ : AddSubgroup V)) :
    ∃ D F : AddSubgroup V, InvariantUnder H D ∧ InvariantUnder H F ∧ Gap H D F ∧
      F ≤ E ∧ M ≤ maps A F ∧ ¬M ≤ maps A D := by
  letI : Finite (AddSubgroup V) :=
    Finite.of_injective (fun K : AddSubgroup V => (K : Set V)) SetLike.coe_injective
  let s := {F : AddSubgroup V | InvariantUnder H F ∧ F ≤ E ∧ M ≤ maps A F}
  have m : E ∈ s := ⟨i,le_rfl,inc⟩
  obtain ⟨F,⟨j,l,k⟩,a⟩ := s.toFinite.exists_minimal ⟨_,m⟩
  obtain ⟨D,b,g⟩ := cut H (show F ≠ ⊥ by rintro rfl; exact z k)
  exact ⟨D,F,b,j,g,l,k,fun u => g.1.not_ge (a ⟨b,g.1.le.trans l,u⟩ g.1.le)⟩

theorem extract [Finite V] [Finite A] (i : InvariantUnder H E)
    (sx : Simple H X) (h : In H (maps A E) X) :
    ∃ (D F : AddSubgroup V) (a : InvariantUnder H D) (b : InvariantUnder H F),
      letI := Section.layerAct a b
      Simple H (Section.Layer D F) ∧ (Section.layer a b).domain ≤ E ∧
      ∃ M : AddSubgroup (A →+ V), ∃ L : Section H (A →+ V) X,
        Carrier L M ∧ M ≤ maps A (Section.layer a b).domain ∧
          ¬M ≤ maps A (Section.layer a b).kernel := by
  letI := sx.1
  letI : Finite (A →+ V) := Finite.of_injective (fun f : A →+ V => (f : A → V)) DFunLike.coe_injective
  obtain ⟨L,l⟩ := h
  obtain ⟨M,d⟩ := minimal L sx
  obtain ⟨D,F,a,b,g,c,u,n⟩ := focus i (d.le.trans l) d.nonzero
  refine ⟨D,F,a,b,?_⟩
  letI := Section.layerAct a b
  refine ⟨factor a b g,?_,M,L,d,?_,?_⟩
  · rwa [Section.domain_eq]
  · rwa [Section.domain_eq]
  · rwa [Section.kernel_eq a b g.1.le]

end QIso.Detector

