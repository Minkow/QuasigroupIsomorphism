import Quasigroup.SearchCentralCost

/-! A list for the center is available before any enumeration of
the group, by a sequence of small-index intersections. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble.Search
open Subgroup Linear Cross
universe u v w r
variable {G : Type u} [Group G] {Q : Type v} [Group Q] {π : G →* Q}
    {B L U X Z : Subgroup G} {A R : Subgroup Q}
    {M : Type w} [AddCommGroup M] {ρ : Rep G M} {N a p b : ℕ}

open Short Schreier
variable {J : Type r} [Group J] {S T V : List J}

namespace Source
variable (s : Source J G b)

variable [Finite G]

theorem middle_cost (lim : Nat.card π.ker ≤ N)
    (ab : (s.image T).map π ≤ cent ((s.image T).map π)) :
    s.Cheap T T N := by
  apply s.cheap lim
  intro g hg x hx
  rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
  exact mem_centralizer_iff.mp (ab (mem_map_of_mem _ hx)) _ (mem_map_of_mem _ hg)

theorem computes_middle (lim : Nat.card π.ker ≤ N)
    (ab : (s.image T).map π ≤ cent ((s.image T).map π)) :
    s.image (s.central N T T) = middle (s.image T) :=
  s.central_image (s.middle_cost lim ab)

theorem first_center [(s.image V).Normal] (lim : Nat.card (s.image V) ≤ N) :
    groupOf (s.central N s.gens V) = (cent (s.image V)).comap s.proj := by
  rw [s.central_ok (s.normal_cost lim _),s.all,top_inf_eq]

theorem enlarge_center {n : ℕ} [(s.image V).Normal] (lim : Nat.card (s.image V) ≤ n)
    (eq : groupOf T = (cent B).comap s.proj) :
    groupOf (s.central n T V) = (cent (B ⊔ s.image V)).comap s.proj := by
  rw [s.central_ok (s.normal_cost lim _),eq,cent_sup,Subgroup.comap_inf]

omit [Finite G] in
theorem raw_budget {n : ℕ} (c : s.Cheap T V n)
    {Y : List J} (le : groupOf Y ≤ groupOf T) (len : Y.length ≤ b)
    {x : J} (m : x ∈ V) :
    (intersection (s.same x) Y n).length ≤ 2*b*n := by
  have t : Schreier.Small (groupOf Y) (s.fixed x) n :=
    fun _ a d => c x m _ (fun _ w => le (a _ w)) d
  exact (intersection_size (s.same_iff _) t).trans (by gcongr)

end Source

end QIso.Soluble.Search
