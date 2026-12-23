import Quasigroup.CarryCover

/-! To bound the kernel of the combined representation one only needs the kernel fixing the old table and the new coordinates. No extension of every old motion is assumed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Carry
open Finset Equiv Geometry Follow Factors
universe u v w t
variable {α G Γ Λ : Type u} [Group G] [Group Γ] [Group Λ]
  [Fintype α] {P Q : Table α} {H H' : Stage P} {K K' : Stage Q}
  {m n z k : ℕ} {b : ℝ} {A B : Subgroup (Perm α)}
variable {U : Type u} [Group U]
namespace Cover
variable (d : Cover G Γ) (π : U →* G) (e : Cover U Λ)

theorem bound {A : Subgroup G} {B R : Subgroup U} (ha : Cap A b) (hr : Cap R b)
    (old : ∀ x ∈ B, π x ∈ A) (fresh : ∀ x ∈ B, π x = 1 → x ∈ R) :
    Cap B b := by
  let q : B →* A := (π.comp B.subtype).codRestrict _ fun x => old x.val x.property
  apply Cap.extend q _ ha
  let j : q.ker →* R := (B.subtype.comp q.ker.subtype).codRestrict _ fun x =>
    fresh x.val.val x.val.property (congrArg Subtype.val (MonoidHom.mem_ker.mp x.property))
  apply hr.restrict j
  intro x y h
  exact Subtype.ext (Subtype.ext (congrArg (fun x : R => x.val) h))

theorem pull_cap (old : Cap d.silent b) (residual : Cap π.ker b) :
    Cap (d.pull π).silent b :=
  bound π old residual (fun _ h => h) (fun _ _ h => h)

theorem adjoin_cap (old : Cap d.silent b) (residual : Cap ↥(π.ker ⊓ e.silent) b) :
    Cap (d.adjoin π e).silent b :=
  bound π old residual (fun _ h => h.1) (fun _ h v => ⟨v,h.2⟩)

end Cover

end QIso.Carry

