import Quasigroup.ShearEntries
import Quasigroup.SplitSections

/-! The entire additive endomorphism representation of the
natural special linear group is completely reducible when the
coordinate count is invertible and at least five. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Coefficient
open Matrix
universe u v w
variable {K : Type u} [Field K] {N : Type v} [Fintype N] [DecidableEq N] {i j : N}

open Gluing BlockTest BlockTest.Standard
attribute [local instance] naturalAction adjoint
attribute [local instance 2000] adjointSmul

variable {D : AddSubgroup (EndSpace K N)}

def backMap (R : Equivariant (scales K) (D.map (readHom K N))) :
    EndSpace K N →+ EndSpace K N :=
  coeff.symm.toAddEquiv.toAddMonoidHom.comp (R.f.comp (readHom K N))

variable (R : Equivariant (scales K) (D.map (readHom K N)))

theorem back_eval (x : EndSpace K N) : coeff (backMap R x) = R.f (coeff x) :=
  coeff.apply_symm_apply _

theorem back_intertwines (g : SpecialLinearGroup N K) (x : EndSpace K N) :
    backMap R (g • x) = g • backMap R x := by
  have gen : intertwining (SpecialLinearGroup N K) (backMap R) = ⊤ := by
    apply generated
    intro i j ij a v
    apply coeff.injective
    rw [back_eval,action_entry,action_entry,map_add,R.preserves _ _ ij,back_eval]
  have m : g ∈ intertwining (SpecialLinearGroup N K) (backMap R) := gen.symm ▸ Subgroup.mem_top g
  exact m x

theorem conjugation_split (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [Finite K] [CharP K p]
    (big : 5 ≤ Fintype.card N) (rank : ¬ p ∣ Nat.card N) :
    SplitAll (SpecialLinearGroup N K) (EndSpace K N) := by
  letI := Fintype.ofFinite K
  letI := primeSpace p K K
  intro U h
  let A := (invariant_entries h).split big p rank
  refine ⟨backMap A,?_,?_,back_intertwines A⟩
  · intro v
    obtain ⟨x,hx,e⟩ := A.into (coeff v)
    have t : x = backMap A v := coeff.injective (e.trans (back_eval A v).symm)
    exact t ▸ hx
  intro v hv
  exact coeff.injective ((back_eval A v).trans (A.same _ ⟨v,hv,rfl⟩))

end QIso.Coefficient
