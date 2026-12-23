import Quasigroup.AxisScreenPlacement

/-! One placement in the projection supplies two different tests. The rank estimate bounds how many conjugates lie in H. The small representation screen then applies on all of H. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisScreen
open Subgroup AxisRank AxisOrbit Cross
universe u v w
variable {G W B : Type u} [Group G] [Group W] [Group B]
    {p l q d a r h b : ℕ} {s : Fin 3 → G}
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 15400
set_option synthInstance.maxHeartbeats 190000

variable (π : G →* W) (H : Subgroup G) [Finite G] [Fact l.Prime] [Fact q.Prime]
    (pg : IsPGroup l π.ker) (cop : q.Coprime l) (tame : Common s q)
    (cfg : Placed (H.map π) (π ∘ s) l q p d a r)
    (degree : H.index ≤ 2^d) (count : 0 < r) (fit : 6*d ≤ b*r)

include cfg

omit [Finite G] [Fact l.Prime] [Fact q.Prime] in
theorem light (x : good π.ker H s) : Light π.ker H (atPoint π H x) l d r := by
  obtain ⟨t,proj,e⟩ := cfg
  intro M _ _ k order size ρ ker i
  rw [←exact_ker] at ker
  obtain ⟨σ,h⟩ := Cross.descended (restrict π H) (onto π H) ρ ker
  have f : σ (t i) = ρ (atPoint π H x i) := by
    rw [←h]
    exact congrArg σ (Subtype.ext ((proj i).trans (retained π H x i).symm))
  have u : act σ (t i) = act ρ (atPoint π H x i) := congrArg Units.val f
  rw [←u]
  exact e.thin order size σ i

include pg tame
omit [Fact l.Prime] [Fact q.Prime] in
theorem passed (x : good π.ker H s) : Pass (turn s x.val.val) H p a := by
  obtain ⟨t,proj,e⟩ := cfg
  refine ⟨atPoint π H x,fun _ => rfl,e.primary (restrict π H) (onto π H)
    (restricted π H pg) _ (same π H tame x) ?_⟩
  intro i
  exact Subtype.ext ((retained π H x i).trans (proj i).symm)

include degree cop count fit in
theorem enough : draws π.ker (fun x => Pass (turn s x.val) H p a) b := by
  have pos : ∀ i, π (s i) ∈ H.map π := by
    obtain ⟨t,e,_⟩ := cfg
    intro i
    change (π ∘ s) i ∈ _
    rw [←e]
    exact (t i).property
  obtain ⟨x,m⟩ := hit π H pg cop tame pos
  let y : good π.ker H s := ⟨x,m⟩
  have f : draws π.ker (fun t => t ∈ good π.ker H s) b :=
    success π H pg cop tame y degree (light π H cfg y) count fit
  exact f.mono fun t ht => passed π H pg tame cfg ⟨t,ht⟩

end QIso.AxisScreen

