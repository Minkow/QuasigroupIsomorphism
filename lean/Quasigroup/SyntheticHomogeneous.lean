import Quasigroup.SyntheticIdeal

/-! Homogeneous representatives of affine and ideal points. Normalize the first component when possible, and otherwise use the unique direction of a nonzero vector. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Synthetic
open Finset Rank

variable {P : Space} {a b c d e f g u v w x y z : P.X} {S T : Finset P.X}
variable {h : Horizon P} {i j k l o r s t i' j' k' l' o' r' s' t' : Pt h}
  {p q : Dir h}
variable {F G J : Equiv.Perm (Pt h)}

namespace Vec
variable {U V W : Vec h}

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 760000
abbrev Ambient (h : Horizon P) := K h × Vec h

def finitePoint (o i : Pt h) : Ambient h := (1,position o i)
def idealPoint (p : Dir h) : Ambient h := (0,axis p)

def hom (o : Pt h) (x : P.X) : Ambient h :=
  if n : x ∈ h.H then idealPoint (h := h) ⟨x,n⟩ else finitePoint o ⟨x,n⟩

@[simp] theorem hom_affine (o i : Pt h) :
    hom o i.val = finitePoint o i := dif_neg i.property

@[simp] theorem hom_ideal (o : Pt h) (p : Dir h) :
    hom o p.val = idealPoint p := dif_pos p.property

theorem cases_point (h : Horizon P) (x : P.X) :
    (∃ i : Pt h, i.val = x) ∨ (∃ p : Dir h, p.val = x) := by
  by_cases t : x ∈ h.H
  · exact Or.inr ⟨⟨x,t⟩,rfl⟩
  exact Or.inl ⟨⟨x,t⟩,rfl⟩

theorem hom_ne (o : Pt h) (x : P.X) : hom o x ≠ 0 := by
  rcases cases_point h x with ⟨i,rfl⟩|⟨p,rfl⟩
  · rw [hom_affine]
    exact fun t => one_ne_zero (congrArg Prod.fst t)
  rw [hom_ideal]
  exact fun t => axis_ne _ (congrArg Prod.snd t)

theorem hom_surj (o : Pt h) (X : Ambient h) :
    ∃ x, ∃ A : K h, A • hom o x = X := by
  obtain ⟨a,v⟩ := X
  by_cases m : a = 0
  · subst a
    obtain ⟨p,t⟩ := some_dir v
    obtain ⟨A,d⟩ := on_axis.mp t
    refine ⟨p.val,A,?_⟩
    rw [hom_ideal]
    exact Prod.ext (mul_zero A) d
  refine ⟨(evalAt o (a⁻¹ • v)).val,a,?_⟩
  rw [hom_affine]
  apply Prod.ext
  · exact mul_one _
  change a • position o (evalAt o (a⁻¹ • v)) = v
  rw [position_eval,smul_inv_smul₀ m]

end Vec

end QIso.Geometry.Synthetic

