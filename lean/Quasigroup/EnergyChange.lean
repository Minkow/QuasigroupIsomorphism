import Quasigroup.EnergyRename
import Quasigroup.EnergyPiece

/-! Pointed witnesses are intrinsic. Once the image of the named element is fixed, the chosen sets correspond exactly. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Energy
open Finset
universe u v w t
variable {A : Type u} {B : Type v} {H : Type w} {J : Type t}
variable [AddCommGroup A] [AddCommGroup B] {e : A ≃+ B}
  {S U : Finset A} {T V : Finset B}
  (a : carries e.toEquiv S T) (b : carries e.toEquiv U V)

include a b in
theorem next_move (x : A) : carries e.toEquiv (nextTo S U x) (nextTo T V (e x)) := by
  apply a.filter
  intro y
  change e x + e y ∈ V ↔ _
  rw [← map_add]
  exact b (x+y)

include a b in
theorem bridge_move (x y : A) :
    carries e.toEquiv (bridge S U x y) (bridge T V (e x) (e y)) := by
  apply a.filter
  intro z
  change e z + e x ∈ V ∧ e z + e y ∈ V ↔ _
  rw [← map_add,← map_add]
  exact and_congr (b _) (b _)

include a b in
theorem core_move (τ c : ℝ) (x : A) :
    carries e.toEquiv (core S U τ c x) (core T V τ c (e x)) := by
  have k := next_move a b x
  apply k.filter
  intro z
  have d : carries e.toEquiv (partners S U τ x z) (partners T V τ (e x) (e z)) := by
    apply k.filter
    intro w
    change num (bridge T V (e z) (e w)) < τ ↔ _
    rw [(bridge_move a b _ _).size]
    rfl
  exact iff_of_eq (congrArg (fun n => n ≤ c) d.size)

variable [Fintype A] [Fintype B]

omit [Fintype A] [Fintype B] in
include a in
theorem weights_move (x : A) : weight T (e x) = weight S x := by
  apply carries.size (e := e.toEquiv.prodCongr e.toEquiv)
  apply (a.pair a).filter
  rintro ⟨u,v⟩
  change e u + e v = e x ↔ u+v=x
  rw [← map_add,e.injective.eq_iff]

include a in
theorem popular_move (r : ℝ) :
    carries e.toEquiv (popularSums S r) (popularSums T r) := by
  intro x
  rw [popularSums,popularSums,is_common,is_common,a.size]
  change r*num S ≤ weight T (e x) ↔ _
  rw [weights_move a]
  rfl

include a in
theorem equivariant (r : ℝ) (x : A) :
    carries e.toEquiv (piece S r x) (piece T r (e x)) := by
  rw [piece,piece,a.size]
  exact core_move a (popular_move a r) _ _ _

end QIso.Energy

