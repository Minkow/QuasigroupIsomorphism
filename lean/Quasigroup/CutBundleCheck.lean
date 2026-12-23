import Quasigroup.CutBundleCriterion

/-! A computable diagnostic for the exactness of representative coordinates. It uses the same kernel generators as the main scan. -/
set_option autoImplicit false
namespace QIso.Cut
open Subgroup Factors Separation Moving
universe u v w z
variable {G : Type u} [Group G] {W : Type v} [Group W] {f : G →* W}
  {H U V : Subgroup G} {m n : ℕ}

open Separation.Extension
variable {I : Type w} {X : I → Type v} [∀ i, Group (X i)] (π : ∀ i, G →* X i)

variable (q : ∀ i, Component (X i)) (onto : ∀ i, Function.Surjective (π i))
    (pf : Perfect (⊤ : Subgroup G))
    (sep : ∀ x y, (∀ i, π i x = π i y) → x = y)

open Short
variable (L : List G) (K : I → List G) [∀ i, DecidableEq (X i)]
  (gen : groupOf L = ⊤) (ker : ∀ i, groupOf (K i) = (π i).ker)
  {s r : List I} (all : ∀ i, i ∈ s)

def fits (s : List I) (j : I) : Bool :=
  s.all fun i => if test π L K j i then (K j).all fun x => decide (π i x = 1) else true

def lossless (s : List I) : Bool := (scan π L K s).all (fits π L K s)

def Least (π : ∀ i, G →* X i) (j : I) :=
  ∀ i, scalar π j = scalar π i → (π j).ker ≤ (π i).ker

include q onto gen ker all

theorem fits_iff {j : I} (a : scalar π j ≠ ⊤) :
    fits π L K s j = true ↔ Least π j := by
  rw [fits,List.all_eq_true]
  constructor
  · intro h i k
    have m := h i (all i)
    rw [if_pos ((test_iff π q onto L K gen ker a i).mpr k)] at m
    rw [←ker j,on_list]
    simpa only [List.all_eq_true,decide_eq_true_eq,MonoidHom.mem_ker] using m
  intro u i _
  split
  · rename_i h
    have e := u i ((test_iff π q onto L K gen ker a i).mp h)
    rw [←ker j,on_list] at e
    simpa only [List.all_eq_true,decide_eq_true_eq,MonoidHom.mem_ker] using e
  rfl

theorem fits_all [DecidableEq I] (t : Choice π r.toFinset) :
    r.all (fits π L K s) = true ↔ LeastKernels π r.toFinset := by
  rw [List.all_eq_true]
  constructor
  · intro h j i b
    exact (fits_iff π q onto L K gen ker all (t.live _ j.property)).mp
      (h j.val (List.mem_toFinset.mp j.property)) i b.symm
  intro h j a
  have b := List.mem_toFinset.mpr a
  exact (fits_iff π q onto L K gen ker all (t.live _ b)).mpr fun i k => h ⟨j,b⟩ i k.symm

include pf sep in
theorem lossless_iff [DecidableEq I] :
    lossless π L K s = true ↔ Function.Injective (sample π (scan π L K s).toFinset) := by
  have t := choice π q onto L K gen ker all
  exact (fits_all π q onto L K gen ker all t).trans (exact_iff π q onto pf sep t).symm

end QIso.Cut

