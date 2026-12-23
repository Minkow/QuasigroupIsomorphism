import Quasigroup.CutRouterAxis

/-! A stable lift and a membership test for the actual source cut. They depend only on the projection, the retained root lists and the original membership algorithm. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CutRouter
open AxisPlan AxisProduct SliceLift GridPanel CentralOrbit Separation Parabolic
universe u v w
variable {G : Type u} [Group G] {ι : Type u} {C : ι → Type u} [∀ i, Group (C i)]
    {π : G →* ∀ i, C i} {pn : ι → ℕ} [∀ i, Fact (pn i).Prime]
    {a b m p N : ℕ} {k : ι → ℕ} {large : 256*(b+1)^3 < a}
    (d : Chart π pn a b)
    (A : ∀ i, Plan (roof π a i) (pn i) a b (k i) large)
set_option maxHeartbeats 1520000
set_option synthInstance.maxHeartbeats 208000
set_option synthInstance.maxSize 12000

variable (L : ∀ i, Roots (A i).H (k i))

variable [Fintype ι] [Finite G] (P : Presentation π) (w : P.Model)
set_option maxHeartbeats 2550000

include d in
omit [Finite G] in
theorem perfect_image (p : ℕ) : Perfect ((source (extend (keep A p))).map π) := by
  rw [image d]
  apply perfect
  intro i
  by_cases e : pn i = p
  · rw [part,if_pos e]; exact (A i).pf
  rw [part,if_neg e]; exact d.perfect i

include d in
omit [Finite G] in
theorem word_ok (p : ℕ) :
    Short.groupOf (word (list A L p)) = (source (extend (keep A p))).map π := by
  rw [image d]
  exact product _ (lists A L p)

include d in
def compile (p : ℕ) : Route π (source (extend (keep A p))) a :=
  P.assemble w _ (word_ok d A L p) (kernel A p) d.mass (perfect_image d A p)

include d in
theorem length_bound (vol : ∏ i, k i ≤ 2^N) (p : ℕ) :
    (P.raw w (word (list A L p))).length ≤ a + 4*2^N := by
  apply (P.input_length w _ d.mass).trans
  refine Nat.add_le_add le_rfl ((length _ (fun i => (L i).wide) ?_).trans
    (Nat.mul_le_mul_left _ vol))
  intro i
  unfold list
  split
  · exact (L i).first
  exact (L i).second

end QIso.CutRouter

