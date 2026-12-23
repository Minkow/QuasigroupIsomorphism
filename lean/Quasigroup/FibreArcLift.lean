import Quasigroup.FibreArcScan
import Quasigroup.FibreArcMoves

/-! Lift a prescribed feasible base point by testing rows and applying the domain filter. The offset obtained by existential elimination in the row model occurs only in the proof. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreArc
open Consistency Glue Glue.Active Finset
universe u v w t r
variable {I : Type u} {K : I → Type u} [∀ i, Group (K i)]
    {J : Type w} {strip : J → Finset I} {A : System K strip}
    {G : Type t} [Group G] {H : Type r} [Group H]
    {π : H →* G} {D : Extension K π} {B : Extension.Tests π J}
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 18000
variable (F : SimpleBuild K) [Fintype I] [Finite J] [Nonempty J] [∀ i, Finite (K i)]
variable (m : Model D B A) (h : A.Full) (q : BatchSlice.Test B)
    [∀ i, Fintype (F.Factor i)]

def lift (D : Extension K π) (q : BatchSlice.Test B) (strip : J → Finset I) (g : H) :=
  g * (F.flat D).shift (solve (scan F (direct D q strip g)))

include m h in
theorem lifted (g : H) (hp : ∃ u, π u = π g ∧ ∀ j, B.ok u j) :
    π (lift F D q strip g) = π g ∧ ∀ j, B.ok (lift F D q strip g) j := by
  obtain ⟨x,hx⟩ := (m.choices g).mp hp
  let T := scan F (direct D q strip g)
  have w : ∃ f, Satisfies (F.initial h (m.offset g)) f :=
    ⟨_,(F.exact h _ _).mpr hx⟩
  have e : Satisfies (F.initial h (m.offset g)) (solve T) :=
    solved (accurate F _ h (direct_iff m q g)) (F.network h _) w
  refine ⟨by rw [lift,map_mul,(F.flat D).projected,mul_one],?_⟩
  change ∀ j, B.ok (g * D.shift (F.pack.symm (solve T))) j
  rw [m.all,←F.exact h,MulEquiv.apply_symm_apply]
  exact e

def seeds (D : Extension K π) (q : BatchSlice.Test B) (strip : J → Finset I) :=
  moves F D (scan F (diffs (direct D q strip 1)))

include m h in
theorem seed_set : {x | x ∈ (seeds F D q strip).toList} = F.changes h D :=
  changes F h (accurate F _ h (homogeneous (direct_iff m q 1))) D

end QIso.FibreArc

