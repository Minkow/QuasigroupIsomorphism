import Quasigroup.FibreTrailPieces

/-! The transposed differences of all corrected pieces belong to one list, even if the test elements do not commute. Only their sum has to lie in the kernel. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreTrail
open Finset Module Gluing Glue Glue.Family
universe u v w
variable {α : Type u} [Fintype α] {P : Table α} {V : Family P} {h a : ℕ}
    {k : Type v} [Field k] {E : V.Names → Type w} [∀ i, AddCommGroup (E i)]
    [∀ i, Module k (E i)] {L : V.Equations a k E}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 16500

variable {G S : Finset V.Names} {d : ℕ} (s t u : Family.Lift L)
    (C : Recovery L (G ∪ S) h) (few : S.card ≤ h)
    (room : a*(2*h+1) ≤ d)
    (good : ∀ x i, i ∈ G → triple s.map t.map u.map x i = 0)

theorem transpose (l : Dual k (Space L.D)) :
    L.boundary.dualMap ((triple s.induce t.induce u.induce).dualMap l) =
      (triple s.map t.map u.map).dualMap (L.boundary.dualMap l) := by
  apply LinearMap.ext
  intro y
  simp only [LinearMap.dualMap_apply,triple,diff,LinearMap.comp_apply,LinearMap.sub_apply,
    LinearMap.id_apply,map_sub,s.motion.rel,t.motion.rel,u.motion.rel]

include C room good in
theorem common (l : Dual k (Space L.D)) (j : V.Strip a) :
    (triple s.induce t.induce u.induce).dualMap (C.part l j) ∈
      listed L.boundary d (spread3 S s.p t.p u.p) := by
  refine ⟨⟨_,?_,triple_based s.motion.second t.motion.second u.motion.second (C.local_part l j)⟩,?_⟩
  · exact (spread3_size _ _ _ _).trans (Nat.mul_le_mul_left 8
      ((C.short _).trans (Nat.add_le_add_left room 1)))
  rw [transpose]
  exact good_removed s.single t.single u.single good (C.basic _ _)

include C few room good in
theorem relation (size : 3 ≤ a) (l : Dual k (Space L.D)) (hl : L.boundary.dualMap l = 0) :
    (triple s.induce t.induce u.induce).dualMap l ∈ Z L.boundary d := by
  have roots : (spread3 S s.p t.p u.p).card ≤ 8*d :=
    (spread3_size _ _ _ _).trans (Nat.mul_le_mul_left 8 (few.trans (by
      have e := Nat.mul_le_mul_right (2*h+1) size
      omega)))
  have sub : detected L.boundary (listed L.boundary d (spread3 S s.p t.p u.p)) ≤ Z L.boundary d :=
    le_iSup_of_le _ (le_iSup_of_le roots le_rfl)
  apply sub
  constructor
  · have parts : (∑ j, (triple s.induce t.induce u.induce).dualMap (C.part l j)) ∈
        Submodule.span k (listed L.boundary d (spread3 S s.p t.p u.p)) :=
      Submodule.sum_mem _ fun j _ => Submodule.subset_span (common s t u C room good l j)
    rwa [← map_sum,C.cancel l hl] at parts
  change L.boundary.dualMap ((triple s.induce t.induce u.induce).dualMap l) = 0
  rw [transpose,hl,map_zero]

end QIso.FibreTrail

