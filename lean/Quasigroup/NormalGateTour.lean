import Quasigroup.NormalGateScan

/-! Repackage the computed lists with proofs. Neither choice of quotient nor the true index enters either list. -/
set_option autoImplicit false
namespace QIso.NormalGate
open Short Separation Subgroup
universe u v w
variable {G : Type u} [Group G] {S T U : List G} {b : ℕ}
    {N A : Subgroup G}
set_option maxHeartbeats 950000

open Schreier Isolation
variable [Finite G] {J : Subgroup G} (h : Restriction N J)
  {member : G → List G → Bool} (yes : ∀ g L, member g L = true ↔ g ∈ groupOf L)
  (room : Nat.card G < 2^(b+1)) (gen : groupOf S = ⊤) (span : groupOf T = N)

omit [Finite G] in
theorem displayed {J : Subgroup G} (F : Tour J b) : groupOf F.lists.2 = J := by
  change groupOf (F.keys.map _) = J
  rw [Sims.project,F.all,← MonoidHom.range_eq_map,range_subtype]

include h yes room gen span

theorem presented : groupOf (trial member S T b).2 = J := by
  rw [same h yes room gen span]
  exact displayed _

def assemble : Tour J J.index := by
  let L := trial member S T b
  have e := presented h yes room gen span
  refine ⟨L.1,few h yes room gen span,?_,asKeys e,all_keys e,?_⟩
  · unfold L
    rw [same h yes room gen span]
    exact (traverse gen (passes h yes room gen span) yes le_rfl).cover
  rw [asKeys,List.length_map,List.length_attach,same h yes room gen span,
    Tour.lists,List.length_map]
  exact (traverse gen (passes h yes room gen span) yes le_rfl).short

theorem lists : (assemble h yes room gen span).lists = trial member S T b := by
  rw [Tour.lists,assemble]
  dsimp only
  rw [as_keys]

end QIso.NormalGate

