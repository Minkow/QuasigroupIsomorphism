import Quasigroup.FibreReadOrigin
import Quasigroup.FibreReadSolve

/-! A successful position test leaves a coset whose subgroup fixes the source row. Pull the subgroup back through the retained map. Its action on the row is well defined. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreRead
open Equiv Short Schreier Glue Glue.Family Outline BatchWalk Sweep
universe u
variable {α β δ O G : Type u} [Fintype α] [Fintype β] [Group O] [Group G]
    {P : Table α} {V : Family P} {a n k c : ℕ} {ε : ℝ}
    {b : V.Names → ℝ} {D : Call V a b O}
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000
open Active FibreArchive
variable {Q : Table β} {w : Follow.Ink δ} {i : α → δ} {j : β → δ} {e : α ≃ β}
    (U : Origin D Q w i j e n k) {R : Rows D G} {J : V.Strip a}

structure Slice (R : Rows D G) (J : V.Strip a) where
  g : G
  keys : List G
  fixed : ∀ g ∈ groupOf keys, R.act g J = J

namespace Slice
variable (s : Slice R J)

abbrev domain := (groupOf s.keys).comap R.B.proj
def back := R.B.pull s.keys

theorem spans : groupOf s.back = s.domain := R.B.generates s.keys

def seeds := Gluing.Patch.subgroupList _ s.back s.spans
theorem generates : groupOf s.seeds = ⊤ := Gluing.Patch.subgroup_gen _ s.spans

def lift : s.domain →* D.H := R.B.incl.comp s.domain.subtype
def front := R.r * R.B.incl (R.B.up s.g)
def tail := (U.W.perm s.front).trans e

omit [Fintype β] in
theorem stable (x : s.domain) :
    U.W.perm (s.lift x) '' V.row J.val = V.row J.val := by
  rw [U.W.row_image,←U.perm]
  change V.row (D.B.perm (R.B.incl x.val) J).val = _
  rw [←R.apply,s.fixed _ x.property]

omit [Fintype β] in
theorem stays (x : s.domain) (p : α) :
    U.W.perm (s.lift x) p ∈ V.row J.val ↔ p ∈ V.row J.val := by
  conv_lhs => rw [←s.stable U x]
  exact ⟨fun ⟨_,h,t⟩ => (U.W.perm (s.lift x)).injective t ▸ h,Set.mem_image_of_mem _⟩

def step : s.domain →* Perm ↥(V.row J.val) where
  toFun x := (U.W.perm (s.lift x)).subtypeEquiv (fun p => (s.stays U x p).symm)
  map_one' := by
    ext p
    change U.W.perm (s.lift 1) p.val = p.val
    rw [map_one,map_one,Perm.one_apply]
  map_mul' x y := by
    ext p
    change U.W.perm (s.lift (x*y)) p.val = U.W.perm (s.lift x) (U.W.perm (s.lift y) p.val)
    rw [map_mul,map_mul,Perm.mul_apply]

end Slice

end QIso.FibreRead

