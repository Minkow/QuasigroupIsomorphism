import Supplement.Normalizer.Abelianization
import Supplement.RankCriterion

/-!
# One covector determines the pulled-back form

On an additively irreducible module an invariant pairing is determined
by its values on a single nonzero first argument. Two invariant quadratic
refinements with that pairing differ by an invariant additive map. A moved
vector supplies a nonzero element of its kernel, in every characteristic.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Implementer
open Module Polar Subgroup
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {T : Subgroup (V ≃ₗ[K] V)}

def Spans (T : Subgroup (V ≃ₗ[K] V)) : Prop :=
  ∀ H : AddSubgroup V, Stable T H → ∀ x ∈ H, x ≠ 0 → ∀ y, y ∈ H

def Moves (T : Subgroup (V ≃ₗ[K] V)) : Prop := ∃ g : T, ∃ x, g.val x ≠ x

def Carries (T : Subgroup (V ≃ₗ[K] V)) (f : V ≃ₗ[K] V) : Prop :=
  ∀ g : T, ∃ h : T, ∀ x, f (g.val x) = h.val (f x)

abbrev Carriers (T : Subgroup (V ≃ₗ[K] V)) := {f // Carries T f}

variable (O : Model K V) (sub : T ≤ fullGroup O) (irr : Spans T) (mv : Moves T)

def row (f : V ≃ₗ[K] V) (z : V) : Dual K V :=
  (O.B.right (f z)).comp f.toLinearMap

include sub in
theorem invariant (f : Carriers T) (g : T) (x y : V) :
    O.B (f.val (g.val x)) (f.val (g.val y)) = O.B (f.val x) (f.val y) ∧
    O.q (f.val (g.val x)) = O.q (f.val x) := by
  obtain ⟨h,k⟩ := f.property g
  rw [k,k]
  exact ⟨(sub h.property).1 _ _,(sub h.property).2 _⟩

include sub irr in
theorem same_pairing (f h : Carriers T) {z : V} (nz : z ≠ 0)
    (eq : row O f.val z = row O h.val z) :
    ∀ x y, O.B (f.val x) (f.val y) = O.B (h.val x) (h.val y) := by
  let H : AddSubgroup V := {
    carrier := {x | ∀ y, O.B (f.val x) (f.val y) = O.B (h.val x) (h.val y)}
    zero_mem' y := by rw [map_zero,map_zero,O.B.zero_left,O.B.zero_left]
    add_mem' {u v} a b y := by rw [map_add,map_add,O.B.add_left,O.B.add_left,a y,b y]
    neg_mem' {u} a y := by
      rw [←zero_sub u,map_sub,map_sub,O.B.sub_left,O.B.sub_left,
        map_zero,map_zero,O.B.zero_left,O.B.zero_left,a y] }
  have st : Stable T H := by
    intro g hg x hx y
    obtain ⟨y,rfl⟩ := g.surjective y
    let t : T := ⟨g,hg⟩
    exact ((invariant O sub f t x y).1.trans (hx y)).trans (invariant O sub h t x y).1.symm
  exact irr H st z (fun y => DFunLike.congr_fun eq y) nz

include sub irr mv in
theorem same_values (f h : Carriers T)
    (b : ∀ x y, O.B (f.val x) (f.val y) = O.B (h.val x) (h.val y)) :
    ∀ x, O.q (f.val x) = O.q (h.val x) := by
  cases m : O.marked with
  | false => rw [(O.plain m).1]; exact fun _ => rfl
  | true =>
    let d : V →+ K := {
      toFun x := O.q (f.val x) - O.q (h.val x)
      map_zero' := by rw [map_zero,map_zero,sub_self]
      map_add' x y := by
        rw [map_add,map_add,(O.extra m).2.2,(O.extra m).2.2,b]
        abel }
    have fix (g : T) (x : V) : d (g.val x) = d x :=
      congrArg₂ (· - ·) (invariant O sub f g x x).2 (invariant O sub h g x x).2
    have st : Stable T d.ker := by
      intro g hg x hx
      exact AddMonoidHom.mem_ker.mpr ((fix ⟨g,hg⟩ x).trans (AddMonoidHom.mem_ker.mp hx))
    obtain ⟨g,x,e⟩ := mv
    have k : g.val x - x ∈ d.ker := AddMonoidHom.mem_ker.mpr (by rw [map_sub,fix,sub_self])
    exact fun y => sub_eq_zero.mp (AddMonoidHom.mem_ker.mp
      (irr _ st _ k (sub_ne_zero.mpr e) y))

include sub irr mv in
theorem same_row (f h : Carriers T) {z : V} (nz : z ≠ 0)
    (eq : row O f.val z = row O h.val z) : h.val * f.val⁻¹ ∈ fullGroup O := by
  have b := same_pairing O sub irr f h nz eq
  have q := same_values O sub irr mv f h b
  constructor
  · intro x y
    obtain ⟨x,rfl⟩ := f.val.surjective x
    obtain ⟨y,rfl⟩ := f.val.surjective y
    change O.B (h.val (f.val.symm (f.val x))) (h.val (f.val.symm (f.val y))) = _
    rw [f.val.symm_apply_apply,f.val.symm_apply_apply,b]
  intro x
  obtain ⟨x,rfl⟩ := f.val.surjective x
  change O.q (h.val (f.val.symm (f.val x))) = _
  rw [f.val.symm_apply_apply,q]

end QIso.Supplement.Implementer
