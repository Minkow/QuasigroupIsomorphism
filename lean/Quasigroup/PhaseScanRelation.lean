import Quasigroup.PhaseScanColumns

/-! Test a signed relation against the original generators. Equality of maps on the whole abelian layer follows from the column description. -/
set_option autoImplicit false
namespace QIso.PhaseScan
open Subgroup Short Shifts
universe u v w r t
variable {G : Type u} [Group G] {S : List G} {A : Type v} [AddCommGroup A]
    {I : Type w} {R : Type r} [AddCommGroup R]
    {P : Action G I A R}
set_option maxHeartbeats 650000

def evaluate (R : Type r) [AddCommGroup R] (e : Eight I) : (I → R) →+ R where
  toFun u := delta u e
  map_add' u v := delta_add u v e
  map_zero' := by simp [delta,four]

theorem relation (h : P.Layer (groupOf S)) (e : Eight I) :
    delta P.L e = 0 ↔ ∀ g ∈ S, delta (P.offset g) e = 0 := by
  have v : delta P.L e = 0 ↔ (imageRows P.L).range ≤ (evaluate R e).ker := by
    constructor
    · rintro f _ ⟨a,rfl⟩
      change delta (imageRows P.L a) e = 0
      rw [delta_eval,f,AddMonoidHom.zero_apply]
    · intro m
      exact AddMonoidHom.ext fun a => m (show imageRows P.L a ∈ (imageRows P.L).range
        from ⟨a,rfl⟩)
  rw [v,←columns h,AddSubgroup.closure_le]
  constructor
  · exact fun k g m => k ⟨g,m,rfl⟩
  · rintro k _ ⟨g,m,rfl⟩
    exact k g m

end QIso.PhaseScan

