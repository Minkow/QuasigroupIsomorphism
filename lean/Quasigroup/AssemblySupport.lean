import Quasigroup.AssemblyProjection

/-! Lifts from distinct slots have disjoint output support. The generated group contains a lift of every simultaneous choice. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Assembly
open Finset Fourier Shifts
universe u v w s t i j
variable {A : Type u} [AddCommGroup A] {I : Type v} [Fintype I] [DecidableEq I]
  {V : I → Type w} [∀ i, AddCommGroup (V i)]
  (e : A ≃+ (∀ i, V i))
variable (p : I → ℕ) [∀ i, Fact (Nat.Prime (p i))] [∀ i, Module (ZMod (p i)) (V i)]
variable (M : ∀ i, Finset (A →+ (V i →+ ZMod (p i))))

omit [Fintype I] in
theorem self (i : I) (L : A →+ (V i →+ ZMod (p i))) (h : A) :
    P e p i (lift e p i L h) = L h := by
  ext x
  apply primitive_inj
  rw [P_eval]
  change primitive _ (L h (get e i (put e i x))) = _
  rw [same]

omit [Fintype I] in
theorem apart {i j : I} (d : j ≠ i) (L : A →+ (V i →+ ZMod (p i))) (h : A) :
    P e p j (lift e p i L h) = 0 := by
  ext x
  apply primitive_inj
  rw [P_eval]
  change primitive _ (L h (get e i (put e j x))) = primitive _ 0
  rw [other e d.symm,map_zero,AddChar.map_zero_eq_one,AddChar.map_zero_eq_one]

def raw := univ.biUnion fun i => (M i).image (lift e p i)
def seeds := raw e p M ∪ (raw e p M).image transpose
def group := AddSubgroup.closure (↑(seeds e p M) : Set (Form A))

theorem independent :
    Sparse.IndependentBlocks M (group e p M) (P e p) := by
  intro i L a
  refine ⟨lift e p i L,AddSubgroup.subset_closure ?_,self e p i L,fun j d => apart e p d L⟩
  exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ a⟩)

theorem joint :
    Sparse.Assembles (fun i => P e p i) M (group e p M) :=
  Sparse.blocks _ _ _ (independent e p M)

end QIso.Assembly

