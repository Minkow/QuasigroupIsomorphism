import Quasigroup.FibreNodeGlue

/-! Transport an ordered pair of elements of one simple factor by an actual lift. The carrier is a disjoint union of squares, without a permutation domain as large as the full extension. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreNode
open Consistency Glue Glue.Active Equiv
universe u
variable {I G H J X : Type u} [Group G] [Group H] {T : I → Type u} [∀ i, Group (T i)]
    {π : H →* G} {D : Extension T π} (B : Extension.Tests π J)
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 17000
variable [Fintype I] [∀ i, IsSimpleGroup (T i)] (na : ∀ i, Diagonal.Nonabelian (T i))

abbrev Label (T : I → Type u) := Σ i, T i × T i

def image (D : Extension T π) (na : ∀ i, Diagonal.Nonabelian (T i))
    (g : H) (i : I) (x : T i) : T (D.move na g i) :=
  D.byLift g (Pi.mulSingle i x) (D.move na g i)

theorem track (g : H) (i : I) (x : T i) :
    Pi.mulSingle (D.move na g i) (image D na g i x) = D.byLift g (Pi.mulSingle i x) := by
  funext j
  by_cases e : j = D.move na g i
  · subst j
    exact Pi.mulSingle_eq_same _ _
  obtain ⟨k,rfl⟩ := (D.move na g).surjective j
  rw [Pi.mulSingle_eq_of_ne e]
  exact ((D.track na g _ k).mpr (Pi.mulSingle_eq_of_ne
    (show k ≠ i from fun t => e (congrArg (D.move na g) t)) x)).symm

def act (D : Extension T π) (na : ∀ i, Diagonal.Nonabelian (T i)) (g : H)
    (z : Label T) : Label T :=
  ⟨D.move na g z.1,image D na g z.1 z.2.1,image D na g z.1 z.2.2⟩

def code (z : Label T) : I × (∀ i, T i) × (∀ i, T i) :=
  ⟨z.1, Pi.mulSingle z.1 z.2.1,Pi.mulSingle z.1 z.2.2⟩

omit [Fintype I] [∀ i, IsSimpleGroup (T i)] in
theorem faithful : Function.Injective (@code I T _) := by
  rintro ⟨i,a,b⟩ ⟨j,c,d⟩ e
  obtain ⟨rfl,f⟩ : i = j ∧ _ := Prod.mk.inj e
  obtain ⟨p,q⟩ := Prod.mk.inj f
  have u : a = c := by simpa using congrFun p i
  have v : b = d := by simpa using congrFun q i
  rw [u,v]

theorem transport (g : H) (z : Label T) :
    code (act D na g z) =
      (D.move na g (code z).1,D.byLift g (code z).2.1,D.byLift g (code z).2.2) := by
  simp only [code,act,track na]

end QIso.FibreNode

