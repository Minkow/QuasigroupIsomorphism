import Supplement.SimpleRingCriterion

/-!
# Double multiplication on a central simple algebra

A left-right invariant submodule is a two-sided ideal. A map commuting
with both actions is multiplication by a central element. Finite density
therefore realizes every linear map by left and right multiplication.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Matrix
open Module
universe v w
variable {K : Type w} [Field K] {R : Type v} [Ring R]

def Central (K : Type w) [Field K] (R : Type v) [Ring R] [Algebra K R] : Prop :=
  ∀ x : R, (∀ y, y*x = x*y) → ∃ c : K, algebraMap K R c = x

def bimodule (R : Type v) [Ring R] : Subring (AddMonoid.End R) :=
  Subring.closure {f | ∃ a b : R, ∀ x, f x = a*x*b}

def left (a : R) : bimodule R :=
  ⟨AddMonoidHom.mulLeft a,Subring.subset_closure ⟨a,1,fun _ => (mul_one _).symm⟩⟩

def right (a : R) : bimodule R :=
  ⟨AddMonoidHom.mulRight a,Subring.subset_closure ⟨1,a,fun x => by
    change x*a = 1*x*a
    rw [one_mul]⟩⟩

theorem Simple.bimodule_simple [Nontrivial R] (s : Simple R) : IsSimpleModule (bimodule R) R := by
  rw [isSimpleModule_iff]
  refine ⟨fun U => ?_⟩
  let I : Submodule R R := {
    toAddSubmonoid := U.toAddSubmonoid
    smul_mem' a _ h := U.smul_mem (left a) h }
  have t (a : R) (ha : a ∈ I) (b : R) : a*b ∈ I := U.smul_mem (right b) ha
  rcases s I t with e|e
  · left
    apply bot_unique
    intro x hx
    have h : x ∈ I := hx
    rwa [e] at h
  right
  apply top_unique
  intro x _
  exact (show x ∈ I by rw [e]; trivial)

theorem center_coefficient [Algebra K R] (z : Central K R) (f : End (bimodule R) R) :
    ∃ c : K, ∀ x, f x = c • x := by
  have l (x : R) : f x = x * f 1 := by
    have e : f (x*1) = x * f 1 := map_smul f (left x) 1
    rwa [mul_one] at e
  have r (x : R) : f x = f 1 * x := by
    have e : f (1*x) = f 1 * x := map_smul f (right x) 1
    rwa [one_mul] at e
  obtain ⟨c,e⟩ := z (f 1) (fun x => (l x).symm.trans (r x))
  exact ⟨c,fun x => by rw [r x,Algebra.smul_def,e]⟩

theorem all_maps [Finite R] [Nontrivial R] [Algebra K R]
    (s : Simple R) (z : Central K R) (f : End K R) : f.toAddMonoidHom ∈ bimodule R := by
  letI := s.bimodule_simple
  have comm (g : End (bimodule R) R) (x : R) : f (g x) = g (f x) := by
    obtain ⟨c,h⟩ := center_coefficient z g
    rw [h,h,map_smul]
  obtain ⟨a,ha⟩ := finite_density (bimodule R) f.toAddMonoidHom comm
  have eq : f.toAddMonoidHom = a.val := AddMonoidHom.ext (fun x => (ha x).symm)
  rw [eq]
  exact a.property

end QIso.Supplement.Matrix
