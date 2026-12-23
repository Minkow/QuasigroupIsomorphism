import Quasigroup.BlockScanLayout

/-! A nonzero vector supported in one block of any competing layout has an orbit split by the individual coordinates. This comparison does not require that the competing layout be finest. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BlockScan
open Module Submodule CyclicScan Short
universe u v w
variable {p : ℕ} [Fact p.Prime] {V : Type v} [AddCommGroup V] [Module (ZMod p) V]
  {G : Type u} [Group G] [DistribMulAction G V] (D : Finest.Layout p G V)
  {x : V} {O : Finset V} {L : List V}
set_option maxHeartbeats 460000

def Only (x : V) (i : D.I) := ∀ j, j ≠ i → D.coord x j = 0

theorem source : ∃ x : V, x ≠ 0 ∧ ∃ i, Only D x i := by
  obtain ⟨u,d⟩ := exists_ne (0 : D.U)
  obtain ⟨i⟩ := D.inh
  let x := D.coord.symm (Pi.single i u)
  have e : D.coord x = Pi.single i u := D.coord.apply_symm_apply _
  refine ⟨x,?_,i,fun j n => ?_⟩
  · intro h
    have r : D.coord x i = u := by rw [e,Pi.single_eq_same]
    rw [h,map_zero,Pi.zero_apply] at r
    exact d r.symm
  · rw [e,Pi.single_eq_of_ne n]

theorem travels {i : D.I} (h : Only D x i) (g : G) : Only D (g • x) (D.perm g i) := by
  intro k d
  obtain ⟨j,rfl⟩ := (D.perm g).surjective k
  exact (Finest.zero D.coord D.maps g x j).mpr (h _ (fun e => d (congrArg (D.perm g) e)))

theorem unique_support {i : D.I} (h : Only D x i) (nz : x ≠ 0) : D.coord x i ≠ 0 := by
  intro e
  apply nz
  apply D.coord.injective
  rw [map_zero]
  funext j
  by_cases d : j = i
  · exact d ▸ e
  · exact h j d

theorem zero_span (i : D.I) (h : ∀ y ∈ O, D.coord y i = 0) (m : x ∈ span (ZMod p) (O : Set V)) :
    D.coord x i = 0 := by
  induction m using span_induction with
  | mem y k => exact h y k
  | zero => simp
  | add a b _ _ u v => rw [map_add,Pi.add_apply,u,v,add_zero]
  | smul a b _ u => rw [map_smul,Pi.smul_apply,u,smul_zero]

variable [DecidableEq V]

def screen (O : Finset V) (i : D.I) := O.filter (fun y => D.coord y i ≠ 0)

theorem screens (pure : ∀ y ∈ O, ∃ j, Only D y j) (i : D.I) :
    Split p O (screen D O i) := by
  refine ⟨Finset.filter_subset ..,Submodule.disjoint_def.mpr ?_⟩
  intro x a b
  apply D.coord.injective
  rw [map_zero]
  funext j
  by_cases d : j = i
  · subst j
    apply zero_span D _ _ b
    intro y h
    obtain ⟨m,n⟩ := Finset.mem_sdiff.mp h
    exact by_contra fun e => n (Finset.mem_filter.mpr ⟨m,e⟩)
  · apply zero_span D _ _ a
    intro y h
    obtain ⟨m,n⟩ := Finset.mem_filter.mp h
    obtain ⟨k,f⟩ := pure y m
    have t : i = k := by_contra (fun e => n (f i e))
    exact f j (by rwa [←t])

end QIso.BlockScan

