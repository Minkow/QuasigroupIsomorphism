import Quasigroup.CoupledKernel

/-! Use a fresh exterior color outside one orbit. The target
coloring is read after applying the full current representative,
which includes both coordinates. -/
set_option autoImplicit false
namespace QIso.Coupled
open Short Schreier Glue
universe u v w z r t
variable {G : Type u} [Group G] {F : Type v} [Group F] {C : Type w} [Group C]
  {Y : Type z} [MulAction G Y] [MulAction F Y] [MulAction C Y]
  {A : Type r}

structure Methods (G : Type u) (C : Type w) (Y : Type z) (A : Type r) where
  sectionAt : List G → Sims.Lifter G C
  colors : List C → (Y → Option A) → (Y → Option A) → State C

structure Valid (m : Methods G C Y A) (π : G →* C) : Prop where
  lift : ∀ S, Sims.Exact (m.sectionAt S) π S
  colors : ∀ S c e, (reply (m.colors S c e)).Correct
    (fun g => g ∈ groupOf S ∧ ∀ y, c y = e (g • y))

namespace Data
variable (d : Data G F C Y) [DecidableEq Y] (x : d.Label)

def mask (c : Y → A) (y : Y) : Option A :=
  if d.label y = x then some (c y) else none

theorem mask_iff (c e : Y → A) (a : C) :
    (∀ y, d.mask x c y = d.mask x e (a • y)) ↔
    ∀ y, d.label y = x → c y = e (a • y) := by
  apply forall_congr'
  intro y
  unfold mask
  rw [d.same]
  by_cases h : d.label y = x <;> simp [h]

variable (m : Methods G C Y A) (c e : Y → A)

def branch (r : G) (T : List G) : State G :=
  let s := m.colors (T.map d.right) (d.mask x c) (d.mask x (fun y => e (r • y)))
  Records.shift r ((m.sectionAt T).pull s)

theorem correct_branch (valid : Valid m d.right)
    (r : G) (T : List G) (inside : groupOf T ≤ d.fixes x) :
    (reply (d.branch x m c e r T)).Correct
      (fun g => g ∈ coset r (groupOf T) ∧ d.agree c e x g) := by
  let p := fun y : Y => e (r • y)
  have t := (valid.lift T).shifted r (P := fun a => ∀ y,
    d.mask x c y = d.mask x p (a • y))
    (valid.colors (T.map d.right) (d.mask x c) (d.mask x p))
  intro g
  refine Iff.trans ?_ (t g)
  refine and_congr_right fun h => ?_
  refine Iff.trans ?_ (d.mask_iff x c p (d.right (r⁻¹*g))).symm
  refine forall_congr' fun y => forall_congr' fun k => ?_
  have eq := d.kernel_on_fiber x (inside (show r⁻¹*g ∈ groupOf T from h)) k
  change c y = e (g • y) ↔ c y = e (r • d.right (r⁻¹*g) • y)
  rw [←eq,mul_smul,smul_inv_smul]

end Data
end QIso.Coupled
