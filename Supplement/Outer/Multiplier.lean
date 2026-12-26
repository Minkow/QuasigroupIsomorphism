import Supplement.Outer.Representatives
import Supplement.FormDual

/-!
# Linear representatives are similitudes

The pulled-back pairing factors through the original pairing by a
linear map. The point stabilizers force that map to be scalar.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Outer
open Module Subgroup Sesqui Submodule
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {T : Subgroup (V ≃ₗ[K] V)} {a b : MulAut (T ⧸ center T)}
  {f g : V ≃ₗ[K] V}

theorem separating_scalar (sep : Separates T) (L : V →+ V)
    (lin : ∀ (c : K) x, L (c • x) = c • L x)
    (comm : ∀ a : T, ∀ x, L (a.val x) = a.val (L x)) :
    ∃ c : K, ∀ x, L x = c • x := by
  apply scalar_of_lines K L lin
  intro x
  by_cases e : x = 0
  · exact ⟨0,by rw [e,map_zero,smul_zero]⟩
  have m : L x ∈ (K ∙ x : Submodule K V) := by
    by_contra n
    obtain ⟨u,t,r,s⟩ := sep x e (L x) n
    exact s ((comm ⟨u,t⟩ x).symm.trans (congrArg L r))
  obtain ⟨c,h⟩ := Submodule.mem_span_singleton.mp m
  exact ⟨c,h.symm⟩

theorem Implements.invariant (h : Implements a f.toAddEquiv) (B : Form K V) (s : T ≤ B.iso)
    (u : T) (x y : V) : B (f (u.val x)) (f (u.val y)) = B (f x) (f y) := by
  obtain ⟨w,_,t⟩ := h u
  change ∀ v, f (u.val v) = w.val (f v) at t
  rw [t,t]
  exact s w.property _ _

variable [Finite V]

theorem Implements.multiplier (h : Implements a f.toAddEquiv) (B : Form K V) (s : T ≤ B.iso)
    (sep : Separates T) : ∃ c : K, ∀ x y, B (f x) (f y) = c * B x y := by
  have ext {u v : V} (e : ∀ y, B u y = B v y) : u = v :=
    (pairing_bijective B).injective (LinearMap.ext e)
  choose F t using fun x => (pairing_bijective B).surjective ((B.right (f x)).comp f.toLinearMap)
  have eq (x y : V) : B (F x) y = B (f x) (f y) := DFunLike.congr_fun (t x) y
  let L : V →+ V := {
    toFun := F
    map_zero' := ext fun y => by rw [eq,map_zero,B.zero_left,B.zero_left]
    map_add' x z := ext fun y => by rw [eq,map_add,B.add_left,B.add_left,eq,eq] }
  have lin (c : K) (x : V) : L (c • x) = c • L x := by
    change F (c • x) = c • F x
    exact ext (fun y => by rw [eq,map_smul,B.scale_left,B.scale_left,eq])
  have comm (u : T) (x : V) : L (u.val x) = u.val (L x) := by
    apply ext
    intro y
    obtain ⟨y,rfl⟩ := u.val.surjective y
    change B (F (u.val x)) (u.val y) = B (u.val (F x)) (u.val y)
    rw [eq,h.invariant B s,s u.property (F x) y,eq]
  obtain ⟨c,l⟩ := separating_scalar sep L lin comm
  change ∀ x, F x = c • x at l
  exact ⟨B.σ c,fun x y => by rw [←eq,l,B.scale_left]⟩

theorem fixed_pairing (h : Implements a f.toAddEquiv) (k : Implements b g.toAddEquiv)
    (B : Form K V) (s : T ≤ B.iso) (sep : Separates T) :
    ⁅f,g⁆ ∈ B.iso := by
  obtain ⟨c,r⟩ := h.multiplier B s sep
  obtain ⟨d,t⟩ := k.multiplier B s sep
  intro x y
  obtain ⟨x,rfl⟩ := (g*f).surjective x
  obtain ⟨y,rfl⟩ := (g*f).surjective y
  rw [ratio,←LinearEquiv.mul_apply,←LinearEquiv.mul_apply,inv_mul_cancel_right,
    LinearEquiv.mul_apply,LinearEquiv.mul_apply,LinearEquiv.mul_apply,LinearEquiv.mul_apply,
    r,t,t,r,mul_left_comm]

end QIso.Supplement.Outer
