import Quasigroup.DiagonalActionSupport

/-! Enumerate elementary matrices by block, two coordinates and one scalar. Repeated identities keep the count exact even in dimension zero. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.DiagonalAction
open Matrix Carry Wiring Wiring.Copies Finset
universe u v w t z
variable (B : Axis.{u}) {I : Type v} (A : I → Axis.{u}) {X : Type w}
  {d T W a n m : ℕ} {η ζ : ℝ}
attribute [local instance] onPoints
variable [Fintype I]

open Short
abbrev Address := Fin B.dim × Fin B.dim × ZMod B.p
abbrev Tag := Σ i, Address (A i)

def shear (v : Address B) : Special B :=
  if h : v.1 ≠ v.2.1 then BlockTest.move (ZMod B.p) h v.2.2 else 1

def generate (j : Tag A) := single A j.1 (shear (A j.1) j.2)

def alphabet := (univ : Finset (Tag A)).toList.map (generate A)

theorem length : (alphabet A).length = ∑ i, (A i).dim^2 * (A i).p := by
  rw [alphabet,List.length_map,length_toList,card_univ,Fintype.card_sigma]
  refine sum_congr rfl fun i _ => ?_
  change Fintype.card (Fin (A i).dim × Fin (A i).dim × ZMod (A i).p) = _
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,ZMod.card,pow_two,mul_assoc]

theorem one_block (i : I) (g : Special (A i)) : single A i g ∈ groupOf (alphabet A) := by
  let H := (groupOf (alphabet A)).comap (single A i)
  have t : H = ⊤ := by
    apply BlockTest.generated
    intro j k ne x
    apply Subgroup.subset_closure
    change single A i (BlockTest.move _ ne x) ∈ (univ : Finset (Tag A)).toList.map (generate A)
    refine List.mem_map.mpr ⟨⟨i,j,k,x⟩,by simp,?_⟩
    simp [generate,shear,ne]
  change g ∈ H
  rw [t]
  trivial

theorem group : groupOf (alphabet A) = (determinant A).ker := by
  apply le_antisymm
  · refine (Subgroup.closure_le _).mpr ?_
    intro g hg
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (show g ∈ alphabet A from hg)
    exact single_det A _ _
  intro g hg
  exact combine A _ g hg (fun i x _ => one_block A i x)

theorem inside (g : Changes A) : g ∈ groupOf (alphabet A) ↔ determinant A g = 1 := by
  rw [group,MonoidHom.mem_ker]

end QIso.DiagonalAction

