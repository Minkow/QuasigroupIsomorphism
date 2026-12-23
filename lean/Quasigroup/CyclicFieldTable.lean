import Quasigroup.CyclicFieldMinimum

/-! Represent an equivariant endomorphism by its value at a cyclic generator. Keep the accepted graphs, so evaluating a scalar only uses lookup. The graph cardinality criterion is justified separately. -/
set_option autoImplicit false
namespace QIso.CyclicField
open CyclicScan Short Module
universe u v w
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    [DecidableEq X] [Fintype X] (S : List G) {x y : X}
set_option maxHeartbeats 540000

variable (a : X) (U : List X)

structure Row (X : Type v) where
  key : X
  points : Finset (X × X)

def records : List (Row X) :=
  (U.map fun b => (⟨b,pairs S a b⟩ : Row X)).filter
    fun r => decide (r.points.card ≤ Fintype.card X)

def scalars := (records S a U).map Row.key

variable {U}

theorem row_iff {r : Row X} :
    r ∈ records S a U ↔ r.key ∈ U ∧ r.points = pairs S a r.key ∧ single S a r.key = true := by
  rcases r with ⟨b,P⟩
  simp [records,single]
  grind

theorem scalar_iff : y ∈ scalars S a U ↔ y ∈ U ∧ single S a y = true := by
  constructor
  · rintro h
    obtain ⟨r,m,rfl⟩ := List.mem_map.mp h
    exact ⟨((row_iff S a).mp m).1,((row_iff S a).mp m).2.2⟩
  · rintro ⟨m,h⟩
    exact List.mem_map.mpr ⟨⟨y,pairs S a y⟩,(row_iff S a).mpr ⟨m,rfl,h⟩,rfl⟩

theorem order_eq :
    scalars S a U = U.filter (single S a) := by
  induction U with
  | nil => rfl
  | cons y U ih =>
    simp only [scalars,records,List.map_cons,List.filter_cons,single] at ih ⊢
    split <;> simp_all only [List.map_cons]

theorem short (U : List X) : (records S a U).length ≤ U.length := by
  simpa only [List.length_map] using List.length_filter_le
    (fun r : Row X => decide (r.points.card ≤ Fintype.card X))
    (U.map fun b => (⟨b,pairs S a b⟩ : Row X))

theorem bounded {r : Row X} (h : r ∈ records S a U) : r.points.card ≤ Fintype.card X :=
  of_decide_eq_true (List.mem_filter.mp h).2
end QIso.CyclicField

