import Quasigroup.CoordinateQuery
import Quasigroup.SiftProjection

/-! One bounded orbit search per listed coordinate. The
homogeneous group of a successful run is independent of the
target. The constraints may include redundant coordinates. -/
set_option autoImplicit false
namespace QIso.Equations
open Short Glue Schreier
universe u v w r
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
   {R : Type r} [AddCommGroup R] {I : Type w}

variable [DecidableEq R] (τ : G → M) (e : M →+ (I → R)) (L : List I) (b : ℕ)

def queries (z : M) := L.map fun i => query τ e i z b

def compute (member : G → List G → Bool) (S : List G) (z : M) : State G :=
  run member (start (select member S)) (queries τ e L b z)

omit [Group G] in
theorem count (z : M) :
    (queries τ e L b z).length = L.length ∧ ∀ q ∈ queries τ e L b z, q.bound = b := by
  refine ⟨List.length_map _,?_⟩
  intro q m
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  rfl

variable {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
include ok

theorem output [Finite G] (S : List G) (z : M) :
    compressed (compute τ e L b member S z) :=
  run_compressed ok (a := start (select member S)) (Schreier.trim ok S) _

variable [Finite R] (law : ∀ a b, τ (a*b) = τ a + τ b)
  (inj : Function.Injective e) (all : ∀ i, i ∈ L) (cap : Nat.card R ≤ b)
include law inj all cap

theorem correct {S : List G} (gen : groupOf S = ⊤) (z : M) :
    (reply (compute τ e L b member S z)).Correct (fun g => τ g = z) := by
  let f := fun i => check τ law e i z b cap
  let d := Schreier.Filter.compile f L all
  have eq : d.tests = queries τ e L b z := by
    change L.flatMap (fun i => [query τ e i z b]) = _
    have aux (T : List I) : T.flatMap (fun i => [query τ e i z b]) = queries τ e T b z := by
      unfold queries
      induction T with
      | nil => rfl
      | cons x T ih => simp [ih]
    exact aux L
  have t := d.answer ok ((Short.generates ok S).trans gen)
  rw [eq] at t
  intro g
  refine Iff.trans ?_ (t g)
  exact inj.eq_iff.symm.trans funext_iff

end QIso.Equations
