import Supplement.Recognition.Radical

/-!
# A local subgroup stabilizes a nonzero singular subspace

We apply the fixed point argument to the image of the perpendicular of
the fixed space in the quotient by the fixed space. Its fixed coset
immediately yields a singular displacement, unless the image is zero.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Polar
open Isometry (perp)
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  [Finite K] [Finite V] {p : ℕ} [Fact p.Prime] [CharP K p]
  {T : Subgroup (V ≃ₗ[K] V)} {A : Subgroup T} {O : Model K V}

theorem local_subspace [Nontrivial V] (l : Local p A) :
    ∃ U : Submodule K V, U ≠ ⊥ ∧ U ≠ ⊤ ∧ Preserves A U := by
  obtain ⟨N,pg,h,c⟩ := l
  exact ⟨fixed N,fixed_nonzero pg,fixes_proper h,fixed_stable c⟩

theorem local_singular (s : T ≤ fullGroup O) (l : Local p A) :
    ∃ U : Submodule K V, U ≠ ⊥ ∧ Totally O U ∧ Preserves A U := by
  obtain ⟨N,pg,h,c⟩ := l
  let L := fixed N
  refine ⟨singularPart O L,?_,singularPart_totally _ _,
    singularPart_preserved O L s (fixed_stable c)⟩
  intro none
  have st : Preserves N L := fun g m x hx => (hx g m).symm ▸ hx
  apply h.not_ge
  refine symmetry_bound s ?_ none
  by_contra t
  obtain ⟨x,hx,n,w⟩ := fixed_mod pg st (st.perpendicular s) t
  apply n
  intro g m
  have a : g.val x - x ∈ L := w g m
  have e := q_orth O (hx _ a)
  rw [add_sub_cancel,(s g.property).2,eq_comm,add_eq_left] at e
  have z : g.val x - x ∈ singularPart O L := ⟨a,displacement s m x,e⟩
  rwa [none,mem_bot,sub_eq_zero] at z

end QIso.Supplement.Recognition
