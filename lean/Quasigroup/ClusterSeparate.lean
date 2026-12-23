import Quasigroup.ClusterProjection
import Quasigroup.ClusterBudget

/-! The prime-coordinate tests lose no defect. The coordinate claim is valid for any jointly generating input family. -/
set_option autoImplicit false
namespace QIso.Cluster
open Finset
universe u v w t s i j
variable {I : Type i} [Fintype I] {G : I → Type u} [∀ i, AddCommGroup (G i)]
  [∀ i, Fintype (G i)] (p : I → ℕ) [∀ i, NeZero (p i)] [∀ i, Module (ZMod (p i)) (G i)]
  {X : Type v} [AddCommGroup X] {n : ℕ} [NeZero n] {S : Finset (X → ZMod n)}
  (ι : ∀ i, G i →+ X)

def Generates (ι : ∀ i, G i →+ X) := ∀ x, ∃ u : ∀ i, G i, ∑ i, ι i (u i) = x

omit [∀ i, Fintype (G i)] [∀ i, Module (ZMod (p i)) (G i)] [∀ i, NeZero (p i)] in
theorem canonical_slots [DecidableEq I] :
    Generates (fun i => AddMonoidHom.single G i) :=
  fun x => ⟨x,univ_sum_single x⟩

theorem separates_rows (a : Actual S) (g : Generates ι)
    (v : ∀ i, ∀ f ∈ projected (ι i) (p i) S, f = 0) : ∀ f ∈ S, f = 0 := by
  intro f h
  obtain ⟨L,rfl⟩ := a f h
  funext x
  obtain ⟨u,rfl⟩ := g x
  change L (∑ i, ι i (u i)) = 0
  rw [map_sum]
  apply sum_eq_zero
  intro i _
  exact (restrict_zero (ι i) L (p := p i) (u i)).mp
    (congrFun (v i _ (mem_image_of_mem _ h)) _)

variable {Y : Type w} [AddCommGroup Y] [Fintype X] [Fintype Y] [DecidableEq X]
  [DecidableEq Y] {xs : List X} {ys : List Y}
  {A : Finset (X →+ Y)} {R r q : ℕ}

theorem actual_errors (t : Tight A q r R) (fx : ∀ x, x ∈ xs) (fy : ∀ y, y ∈ ys) :
    Actual (errors A R xs ys (R^(4*r))) := by
  intro f m
  obtain ⟨F,h,k⟩ := mem_biUnion.mp m
  rw [blocks_eq] at h
  obtain ⟨L,e,_⟩ := (Median.test_iff fx (batch_spec t fx fy h) f).mp k
  exact ⟨L,e⟩

end QIso.Cluster

