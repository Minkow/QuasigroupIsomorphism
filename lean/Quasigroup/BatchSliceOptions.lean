import Quasigroup.BatchSliceRead

/-! Test the base projection once per row. For a coordinate value, intersect its allowed choices across all rows. No common witness for different coordinates is required at this step. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchSlice
open Equiv Glue Glue.Active Glue.Active.System
universe u v w t r
variable {I : Type u} {K : I → Type v} [∀ i, Group (K i)]
    {J : Type w} {strip : J → Finset I}
    {G : Type t} [Group G] {H : Type r} [Group H]
    {π : H →* G} {D : Extension K π} {B : Extension.Tests π J} {A : System K strip}
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 10500
variable [DecidableEq J] {g : H} {L : List (Atom K strip)}
    (m : Local D B A) (h : Exact D B g L)
variable (rows : List J) (er : ∀ j, j ∈ rows)
    [DecidableEq I] [∀ i, DecidableEq (K i)]
    (dom : ∀ i, List (K i)) (ed : ∀ i x, x ∈ dom i)

def pass (L : List (Atom K strip)) := rows.all (has L)

include m h er in
omit [DecidableEq I] [∀ i, DecidableEq (K i)] in
theorem pass_iff : pass rows L = true ↔ g ∈ B.projected := by
  rw [pass,List.all_eq_true]
  exact ⟨fun p j => (has_iff m h j).mp (p j (er j)),
    fun p j _ => (has_iff m h j).mpr (p j)⟩

def options (L : List (Atom K strip)) (i : I) :=
  (dom i).filter (fun x => rows.all (fits L i x))

include m h er ed

theorem options_iff (i : I) (z : K i) :
    z ∈ options rows dom L i ↔ ∀ j, pin D B g i z j := by
  rw [options,List.mem_filter,and_iff_right (ed i z),List.all_eq_true]
  exact ⟨fun p j => (fits_iff m h _ _ j).mp (p j (er j)),
    fun p j _ => (fits_iff m h _ _ j).mpr (p j)⟩

theorem product_iff (x : ∀ i, K i) : g*D.shift x ∈ D.unaryTest B ↔
    ∀ i, x i ∈ options rows dom L i := by
  rw [unary]
  exact forall_congr' fun i => (options_iff m h rows er dom ed i (x i)).symm

end QIso.BatchSlice

