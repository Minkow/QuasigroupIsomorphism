import Quasigroup.SearchSource

/-! A kernel membership test enumerates a bounded image, retaining
one lift for each element. It also computes the exact order. -/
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

variable (μ : J →* Q) {test : J → Bool} {n : ℕ}

def nontrivialReps (test : J → Bool) (S : List J) (n : ℕ) :=
  (tour test S n).filter (fun t => !(test t))

variable [Finite Q]

theorem enough (lim : Nat.card ((groupOf S).map μ) ≤ n) :
    Schreier.Small (groupOf S) μ.ker n := by
  let key : J → (groupOf S).map μ := fun x =>
    if h : x ∈ groupOf S then ⟨_,mem_map_of_mem μ h⟩ else 1
  refine by_values key lim ?_
  intro x hx y hy k
  have e := congrArg Subtype.val k
  simp only [key,dif_pos hx,dif_pos hy] at e
  rw [MonoidHom.mem_ker,map_mul,map_inv,e,inv_mul_cancel]

variable (ok : ∀ g, test g = true ↔ g ∈ μ.ker) (lim : Nat.card ((groupOf S).map μ) ≤ n)
include ok lim

theorem enumerates {q : Q} : q ∈ (groupOf S).map μ ↔ ∃ x ∈ tour test S n, μ x = q := by
  obtain ⟨f,d⟩ := closed ok (enough μ lim)
  constructor
  · rintro ⟨g,m,rfl⟩
    obtain ⟨t,a,h⟩ := factor ok f d m
    have k := raw_le ok d h
    rw [MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one] at k
    exact ⟨_,a,k⟩
  exact fun ⟨x,m,e⟩ => ⟨_,f.inside x m,e⟩

theorem enumeration_order : (tour test S n).length = Nat.card ((groupOf S).map μ) := by
  obtain ⟨f,_⟩ := closed ok (enough μ lim)
  have h : (↑((tour test S n).map μ).toFinset : Set Q) = (groupOf S).map μ := by
    ext
    rw [Finset.mem_coe,List.mem_toFinset,List.mem_map]
    exact (enumerates μ ok lim).symm
  have k : ((tour test S n).map μ).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact f.unique.imp (fun {x t} ne e => ne
      (MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,e,inv_mul_cancel])))
  change _ = Nat.card ((↑((groupOf S).map μ)) : Set Q)
  rw [←h,Nat.card_coe_set_eq,Set.ncard_coe_finset,
    List.toFinset_card_of_nodup k,List.length_map]

theorem visits {q : Q} : q ∈ (groupOf S).map μ ∧ q ≠ 1 ↔
    ∃ x ∈ nontrivialReps test S n, μ x = q := by
  rw [enumerates μ ok lim]
  constructor
  · rintro ⟨⟨x,m,rfl⟩,h⟩
    refine ⟨x,List.mem_filter.mpr ⟨m,?_⟩,rfl⟩
    simpa only [Bool.not_eq_true',←Bool.not_eq_true,ok,MonoidHom.mem_ker] using h
  rintro ⟨x,m,rfl⟩
  rw [nontrivialReps,List.mem_filter,Bool.not_eq_true',←Bool.not_eq_true,ok,MonoidHom.mem_ker] at m
  exact ⟨⟨x,m.1,rfl⟩,m.2⟩

end QIso.Soluble.Search
