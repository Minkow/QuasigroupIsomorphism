import Quasigroup.AxisStepsPrime

/-! In an irreducible section the normal subgroup of defining prime power order is invisible. The kernel of the action can only grow on passing to a section. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisSteps
open Gluing Tensor Short Schreier Glue Subgroup
universe u v w
variable {G : Type u} [Group G] {V : Type u} [AddCommGroup V] [DistribMulAction G V]
    {X : Type w} [AddCommGroup X] [DistribMulAction G X]
    {D E : AddSubgroup V} {p n e b : ℕ}
set_option maxHeartbeats 775000

open Separation Cross
variable {K H : Subgroup G} [Fact p.Prime] (tor : ∀ v : V, p • v = 0) (simpV : Simple G V)
theorem on_section (R : Section G V X) :
    (additiveRep G V).ker ≤ (additiveRep G X).ker := by
  intro g m
  apply (act_iff _ _).mp
  apply AddMonoidHom.ext
  intro x
  obtain ⟨v,e⟩ := R.onto x
  have a : g • v = v := DFunLike.congr_fun ((act_iff _ _).mpr m) v
  have r := R.equiv g e
  rw [a] at r
  exact R.unique r e

include simpV tor in
theorem kills [Finite V] [H.Normal] (pg : IsPGroup p H) : H ≤ (additiveRep G V).ker := by
  let ρ := additiveRep G V
  haveI := simpV.1
  obtain ⟨d,hd⟩ := mass tor
  have dp : 0 < d := by
    by_contra! t
    have z : d = 0 := by omega
    rw [z,pow_zero] at hd
    haveI := (Nat.card_eq_one_iff_unique.mp hd).1
    obtain ⟨x,y,ne⟩ := exists_pair_ne V
    exact ne (Subsingleton.elim x y)
  have ne := fixed_nonzero ρ pg hd dp
  have full := (simpV.2 _ (fixed_stable ρ H)).resolve_left ne
  intro g m
  apply (act_iff _ _).mp
  exact AddMonoidHom.ext fun v => (show v ∈ fixed ρ H from full.ge (AddSubgroup.mem_top _)) _ m

end QIso.AxisSteps

