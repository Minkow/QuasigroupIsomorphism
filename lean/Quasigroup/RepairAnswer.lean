import Quasigroup.RepairProof

/-! Both rejection and a list answer for an exact equality. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing.Patch
open Short Glue Schreier
universe u v w r t
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M] [DistribMulAction G M]
  {B : Type w} [Group B] {π : G →* B} (P : Patch G M)

namespace Quiet
variable (q : Quiet π M) {fix : M → State G}
    (solve : P.Correction π.ker fix)

include solve
theorem restored (w : M) (s : State G)
    (approx : (reply s).Correct (P.congruence (q.stable P) w).accepts) :
    (reply (Repair.restore fix P.error w s)).Correct (fun g => P.error g = w) := by
  have m := (Records.matches_iff _ _).mpr approx
  match s with
  | none =>
    apply Reply.rejected.mpr
    rintro ⟨g,h⟩
    apply m
    refine ⟨g,?_⟩
    change P.error g - w ∈ q.image P
    rw [h,sub_self]
    exact (q.image P).zero_mem
  | some (u,S) =>
    obtain ⟨hu,gen⟩ := m
    have mem : w - P.error u ∈ q.image P := by
      rw [← neg_sub]
      exact (q.image P).neg_mem hu
    obtain ⟨n,Y,e⟩ := q.available P solve mem
    obtain ⟨hit,_,kern⟩ := q.corrected P solve e
    rw [Repair.restore,e]
    intro g
    change P.error g = w ↔ g ∈ coset (n*u) (groupOf (S.map (Repair.adjust fix P.error) ++ Y))
    rw [q.regenerate P solve gen kern]
    exact P.full_coset hit g

end Quiet
end QIso.Gluing.Patch
