import Supplement.PolarModel.Decomposition
import Supplement.LinearModel.Faithful

/-!
# Detecting a vector by the lifted roots

The common kernel of the displacements is the fixed subspace.
Consequently a nonzero vector has a nonzero matrix coefficient.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarModel
open Module Subgroup Commuting
open Moving (Quasi)
universe v
variable {G V D : Type v} [Group G] [AddCommGroup V] [Field D] [Module D V]
  {ρ : G →* AddAut V} {p : ℕ}
open Polar hiding step
open PolarPair Isometry Recognition
variable {K W : Type v} [Field K] [AddCommGroup W] [Module K W]
  {O : Model K W} {x y z w a b : W}
variable {π : G →* Projectivization (fullGroup O)} {g h : G}
  {s t : Recognition.Derived O}
variable {P Q L M : Pair O}
variable {R : G →* Ops V} {r : Roots π p}
variable {v v' : V}

def Detects (r : Roots π p) (R : G →* Ops V) : Prop :=
  ∀ ⦃v : V⦄, (∀ ⦃a b⦄, Arrow O a b → δ r R a b v = 0) → v = 0

theorem detects [Nontrivial G] (faith : Function.Injective ρ) (d : Dense ρ D)
    (h : Generates r) : Detects r (op ρ) := by
  intro v k
  by_contra n
  apply LinearModel.no_fixed faith d n
  let H : Subgroup G := {
    carrier := {g | ρ g v = v}
    one_mem' := by change ρ 1 v = v; rw [map_one]; rfl
    mul_mem' := by
      intro a b m t
      change ρ (a*b) v = v
      rw [map_mul]
      exact (congrArg (ρ a) (show ρ b v = v from t)).trans m
    inv_mem' := by
      intro a m
      change ρ a⁻¹ v = v
      rw [map_inv]
      exact (ρ a).symm_apply_eq.mpr (Eq.symm m) }
  have e : H = ⊤ := h H (fun _ _ t => sub_eq_zero.mp (k t))
  exact fun g => (Subgroup.eq_top_iff' H).mp e g

theorem exists_entry [Finite K] [Finite W] (h : Detects r R) (u : Parallel r R)
    (n : v ≠ 0) : ∃ x y, Singular O x ∧ Singular O y ∧ entry r R x y v ≠ 0 := by
  by_contra! k
  apply n
  apply h
  intro a b w
  rw [u.decomposition w,AddMonoidHom.add_apply,k _ _ w.snd w.fst,
    k _ _ (w.fst.scale _) w.snd,add_zero]

end QIso.Supplement.PolarModel
