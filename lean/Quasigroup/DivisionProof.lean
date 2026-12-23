import Quasigroup.SequenceProof

/-! The generator cosets at a split are combined only after each
one has visited every block or rejected the branch. -/
set_option autoImplicit false
namespace QIso.Soluble
open Short Schreier Finset
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
open Glue
variable [DecidableEq X] {β n : ℕ} {P : X → G → Prop} {f : Routine G X}
    {S : List G} {U : List X}
variable {B : Plan G X} (work : Works P β n f) (p : Sound β S U B)
    (sol : Bound S X β (n+1)) (size : U.toFinset.card ≤ n+1) (u : G)
include work p sol size

theorem branch_result (t : G) : SeqResult P β n (some (u*t,B.ker)) B.parts
    (branch f u B t) := by
  refine sequence_result work ((sol.restrict p.sub).limit (Nat.le_succ n)) (u*t) (s := some (u*t,B.ker)) (fun _ h => h) B.parts ?_
  intro V h
  have m := p.smaller V h
  exact ⟨p.valid V h,p.positive V h,by omega⟩

theorem branch_iff (t g : G) :
    (reply (branch f u B t).state).denotes g ↔
      g ∈ coset (u*t) (groupOf B.ker) ∧ Matches P U g := by
  refine ((branch_result work p sol size u t).correct g).symm.trans ?_
  apply and_congr_right
  intro _
  constructor
  · intro h x hx
    obtain ⟨V,m,a⟩ := (p.cover x).mp hx
    exact h V m x a
  exact fun h V m x hx => h x ((p.cover x).mpr ⟨V,m,hx⟩)

theorem divide_correct (task : Local P) (inv : Invariant S U.toFinset) :
    (reply (divide f u B).state).Correct (GoalAt P u S U) := by
  let F := ternary _ (compose task inv u)
  unfold divide gather
  refine Records.union_correct F _ ?_
  intro g
  constructor
  · rintro ⟨hg,h⟩
    obtain ⟨t,m,e⟩ := p.factors (u⁻¹*g) hg
    refine ⟨(branch f u B t).state,List.mem_map.mpr
      ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,rfl⟩,(branch_iff work p sol size u t g).mpr ⟨?_,h⟩⟩
    change (u*t)⁻¹*g ∈ groupOf B.ker
    rwa [mul_inv_rev,mul_assoc]
  rintro ⟨s,hs,h⟩
  obtain ⟨w,m,rfl⟩ := List.mem_map.mp hs
  obtain ⟨t,q,rfl⟩ := List.mem_map.mp m
  obtain ⟨a,good⟩ := (branch_iff work p sol size u t g).mp h
  obtain ⟨b,mem,rfl⟩ := mem_coset.mp a
  exact ⟨mem_coset.mpr ⟨_,(groupOf S).mul_mem (p.inside t q) (p.sub mem),(mul_assoc _ _ _).symm⟩,
    good⟩

end QIso.Soluble
