import Quasigroup.NormalGateTest

/-! Commuting with N modulo a normal subgroup A is equivalent to killing just the generator defects. The quotient exists only in this correctness argument. -/
set_option autoImplicit false
namespace QIso.NormalGate
open Short Separation Subgroup
universe u v w
variable {G : Type u} [Group G] {S T U : List G} {b : ℕ}
    {N A : Subgroup G}
set_option maxHeartbeats 950000

variable (N A) [A.Normal]

def gate : Subgroup G :=
  let π := QuotientGroup.mk' A
  (centralizer (N.map π : Set (G ⧸ A))).comap π

theorem normal [N.Normal] : (gate N A).Normal := by
  haveI : (N.map (QuotientGroup.mk' A)).Normal :=
    (inferInstance : N.Normal).map _ (QuotientGroup.mk'_surjective A)
  unfold gate
  infer_instance

variable {N A}

theorem swap (g x : G) :
    ⁅g,x⁆ ∈ A ↔ QuotientGroup.mk' A g * QuotientGroup.mk' A x =
      QuotientGroup.mk' A x * QuotientGroup.mk' A g := by
  rw [← commutatorElement_eq_one_iff_mul_comm,← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).symm

theorem mem (g : G) :
    g ∈ gate N A ↔ ∀ x ∈ N, ⁅g,x⁆ ∈ A := by
  rw [gate,Subgroup.mem_comap,mem_centralizer_iff]
  constructor
  · exact fun h x m => (swap g x).mpr (h _ (Subgroup.mem_map.mpr ⟨x,m,rfl⟩)).symm
  intro h x m
  obtain ⟨y,u,rfl⟩ := Subgroup.mem_map.mp m
  exact ((swap _ _).mp (h y u)).symm

theorem enough (span : groupOf T = N) (g : G) :
    g ∈ gate N A ↔ obstruction T g ≤ A := by
  rw [mem]
  constructor
  · intro h
    apply normalClosure_le_normal
    intro z m
    obtain ⟨x,u,rfl⟩ := List.mem_map.mp m
    exact h x (span ▸ (subset_closure u : x ∈ groupOf T))
  intro h
  let π := QuotientGroup.mk' A
  let C := centralizer ({π g} : Set (G ⧸ A))
  have sub : N ≤ C.comap π := by
    rw [← span]
    apply (closure_le _).mpr
    intro x m
    change π x ∈ C
    rw [mem_centralizer_iff]
    intro y e
    obtain rfl := Set.mem_singleton_iff.mp e
    exact (swap _ _).mp (h (subset_normalClosure (List.mem_map.mpr ⟨x,m,rfl⟩)))
  intro x z
  exact (swap _ _).mpr (mem_centralizer_iff.mp (sub z) _ rfl)

end QIso.NormalGate

