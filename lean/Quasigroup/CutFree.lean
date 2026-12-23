import Quasigroup.CutDistinct

/-! Surjectivity onto all representative coordinates follows by isolating one row through an intersection of normal kernels. There is no bound on the number of rows. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cut
open Subgroup Factors Separation Moving
universe u v w z
variable {G : Type u} [Group G] {W : Type v} [Group W] {f : G →* W}
  {H U V : Subgroup G} {m n : ℕ}

open Separation.Extension
variable {I : Type w} {X : I → Type v} [∀ i, Group (X i)] (π : ∀ i, G →* X i)

variable (q : ∀ i, Component (X i)) (onto : ∀ i, Function.Surjective (π i))

def pack : G →* ∀ i, X i where
  toFun g i := π i g
  map_one' := funext fun i => map_one (π i)
  map_mul' g h := funext fun i => map_mul (π i) g h

variable (ne : Function.Injective (scalar π))
include q onto ne

theorem independent_axis [Fintype I] (i : I) (x : X i) :
    Pi.mulSingle i x ∈ (pack π).range := by
  let K (j : I) := (π j).ker
  have t : (⨅ j ∈ Finset.univ.erase i, K j : Subgroup G).map (π i) = ⊤ := by
    apply Diagonal.many _ _ _ (onto i) (fun j => inferInstance) (q i).perfect
    intro j h
    exact different π q onto (fun e => (Finset.mem_erase.mp h).1 (ne e).symm)
  obtain ⟨g,a,b⟩ := mem_map.mp (t.symm ▸ mem_top x)
  refine ⟨g,?_⟩
  funext j
  by_cases e : j = i
  · subst j
    rw [Pi.mulSingle_eq_same]
    exact b
  rw [Pi.mulSingle_eq_of_ne e]
  exact MonoidHom.mem_ker.mp
    (mem_iInf.mp (mem_iInf.mp a j) (Finset.mem_erase.mpr ⟨e,Finset.mem_univ _⟩) :
      g ∈ (π j).ker)

theorem independent_onto [Finite I] : Function.Surjective (pack π) := by
  letI := Fintype.ofFinite I
  apply MonoidHom.range_eq_top.mp
  apply top_unique
  rw [←Subgroup.pi_top]
  apply pi_le_iff.mpr
  intro i
  rintro _ ⟨w,_,rfl⟩
  exact independent_axis π q onto ne i w

end QIso.Cut

