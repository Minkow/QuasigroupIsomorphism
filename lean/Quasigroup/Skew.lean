import Quasigroup.UnitReduction
import Mathlib.Algebra.Module.ZMod

/-! Inside the principal units, isometries are obtained by exponentiating
the trace kernel via y ↦ 1+y. We take the span over the prime ring. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence.Layer
open MulOpposite
universe u
variable {R : Type u} [Ring R] [StarRing R] (L : Layer R)

def skew : AddSubgroup R :=
  AddSubgroup.ofSub {x | x ∈ L.J ∧ x+star x = 0}
    ⟨0,L.J.zero_mem,by simp⟩ (by
      rintro x ⟨hx,ex⟩ y ⟨hy,ey⟩
      rw [← sub_eq_add_neg]
      refine ⟨L.J.sub_mem hx hy,?_⟩
      rw [star_sub,show x-y+(star x-star y) = (x+star x)-(y+star y) from by abel,
        ex,ey,sub_zero])

theorem difference {x y : R} (hx : x ∈ L.J) (hy : y ∈ L.J) :
    L.bump (x-y) (L.J.sub_mem hx hy) = L.bump x hx * (L.bump y hy)⁻¹ := by
  apply Units.ext
  change 1+(x-y) = (1+x)*(1-y)
  rw [mul_sub,mul_one,add_mul,one_mul,L.square hx hy]
  abel

def licensed (H : Subgroup Rˣ) : AddSubgroup R :=
  AddSubgroup.ofSub {x | ∃ h : x ∈ L.J, L.bump x h ∈ H}
    ⟨0,L.J.zero_mem,by rw [show L.bump _ _ = 1 from Units.ext (add_zero 1)]; exact H.one_mem⟩
    (by
      rintro x ⟨hx,ex⟩ y ⟨hy,ey⟩
      rw [← sub_eq_add_neg]
      exact ⟨L.J.sub_mem hx hy,by rw [L.difference hx hy]; exact H.mul_mem ex (H.inv_mem ey)⟩)

def principal (X : Set R) : Set Rˣ := {g | ∃ x ∈ X, ∃ hx : x ∈ L.J, L.bump x hx = g}

variable {p : ℕ} [Module (ZMod p) R]

theorem kernel_basis (X : Set R) (spans : Submodule.span (ZMod p) X =
    L.skew.toZModSubmodule p) :
    Subgroup.closure (L.principal X) = exactGroup R ⊓ L.reduce.ker := by
  have fee : ∀ x ∈ X, x ∈ L.skew := by
    intro x hx
    show x ∈ L.skew.toZModSubmodule p
    rw [← spans]
    exact Submodule.subset_span hx
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x,hx,h,rfl⟩
    exact ⟨(L.kernel x h).mpr (fee x hx).2,MonoidHom.mem_ker.mpr (L.bump_reduce _ _)⟩
  have all : Submodule.span (ZMod p) X ≤
      (L.licensed (Subgroup.closure (L.principal X))).toZModSubmodule p := by
    apply Submodule.span_le.mpr
    exact fun x hx => ⟨(fee x hx).1, Subgroup.subset_closure ⟨x,hx,_,rfl⟩⟩
  rw [spans] at all
  intro g hg
  obtain ⟨x,hx,rfl⟩ := (L.pure g).mp (MonoidHom.mem_ker.mp hg.2)
  have ok : x ∈ L.skew := ⟨hx,(L.kernel _ _).mp hg.1⟩
  exact (show x ∈ L.licensed _ from all ok).choose_spec

end QIso.Congruence.Layer
