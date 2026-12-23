import Quasigroup.TwinProjective

/-! The fourth derived group sees literal equality: the discrepancy on the associated subdirect product takes values in an abelian centralizer. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Twins
open Subgroup Moving
universe u v w t i j
variable {G : Type u} [Group G] {A : Type v} [Group A] {B : Type w} [Group B]
  {R : Subgroup A} {S : Subgroup B} {m n L k : ℕ}

variable {X : Type t} [AddCommGroup X] {Y : Type j} [AddCommGroup Y]

variable {J : Type i} [Group J] (T : Pair G A B) (C : T.Core J)
  {ρ : A →* AddAut X} {σ : B →* AddAut Y} (p : Quasi A) (q : Quasi B) (h : ¬ T.Full)

theorem Projective.onCore (e : Projective ρ σ (T.graph p q h)) (a : commutative σ) :
    ∃ u : X ≃+ Y, ∀ g : J, ∀ x : X, u (ρ (C.X g) x) = σ (C.Y g) (u x) := by
  obtain ⟨u,t⟩ := e
  let F := (across u ρ).comp T.x
  let H := σ.comp T.y
  have m (g : G) : commuteOn σ ((H g)⁻¹ * F g) :=
    t _ _ (T.graph_eq p q h g)
  have c (g b : G) : Commute ((H g)⁻¹ * F g) (H b) := m g (T.y b)
  have d := Discrepancy.vanish F H c (fun g b => a _ _ (m g) (m b))
  refine ⟨u,fun g x => ?_⟩
  have s : (H (C.inc g))⁻¹ * F (C.inc g) = 1 := MonoidHom.mem_ker.mp (d (C.inside g))
  have z := DFunLike.congr_fun (inv_mul_eq_one.mp s) (u x)
  change σ (C.Y g) (u x) = u (ρ (C.X g) (u.symm (u x))) at z
  rw [u.symm_apply_apply] at z
  exact z.symm

end QIso.Twins
