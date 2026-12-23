import Quasigroup.BatchRootPassed

/-! A genuine row comparison determines an attempted tuple. No free choice of its action on other rows can affect that tuple or the resulting values in this row. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchRoot
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard Sweep
universe u v w t
variable {G : Type u} [Group G] {D α β : Type u} {P : Table α} {V : Family P}
  {n c k : ℕ} {ε : ℝ} {s : State G}
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000
variable [Fintype α] (U : Family.Base V G) (M N : Side α D)
    (i j : V.Names) (a : BatchWalk.Access G n c ε) (m : BatchWalk.Room α n)

variable {U M N i j} {g : G} {e : Perm α} (p : Good U M N i j g e)

def values (i : V.Names) (M : Side α D) (e : Perm α) : Choice V M i := fun x => e x.val

theorem target_image (r : Choice V M i) (f : α → α) (old : ∀ x : Root V, f x.val = (U.old g x).val)
    (fresh : ∀ x : ↥(roots V M i), f x.val = r x) :
    f '' Set.range (source V M i) = Set.range (target V M i r) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    rcases x with x|x
    · exact ⟨.inl (U.old g x),(old x).symm⟩
    exact ⟨.inr x,(fresh x).symm⟩
  rintro _ ⟨x,rfl⟩
  rcases x with x|x
  · let y := (U.old g).symm x
    exact ⟨_,⟨.inl y,rfl⟩,(old y).trans (congrArg Subtype.val ((U.old g).apply_symm_apply x))⟩
  exact ⟨_,⟨.inr x,rfl⟩,fresh x⟩

include p
theorem necessary (hg : Has s g) : ∃ f, Accept U M N i j a m s (values i M e) g f ∧
    Set.EqOn f e (part V i) := by
  obtain ⟨f,z,b,t⟩ := p.2.2
  have im : f '' part V i = part V j :=
    (Set.image_congr b).trans (image U M N i j p)
  rw [image U M N i j p] at z
  have old (x : Root V) : f x.val = (U.old g x).val :=
    (b (V.old _ ((V.at_zero _).mp x.property))).trans (p.2.1.const x)
  have fresh (x : ↥(roots V M i)) : f x.val = values i M e x :=
    b (inside V M i ⟨.inr x,rfl⟩)
  refine ⟨f,⟨⟨(gate_iff U i j a m s g).mpr ⟨hg,p.1⟩,?_⟩,
    transfer z (span V M i) (target_image _ f old fresh),?_⟩,b⟩
  · rintro (x|x)
    · exact (old x).symm
    exact (fresh x).symm
  rw [span]
  intro x hx
  exact (same M N i j _ _).mpr ⟨(Side.eq _ _ _ _).mp t hx,reflects z im hx⟩
end QIso.BatchRoot

