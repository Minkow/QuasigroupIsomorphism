import Quasigroup.PGenerators
import Quasigroup.SmallLayer

/-! For a p-group P it suffices to read at most log_p |P| scalar
coordinates of an additive character. The whole zero set is stable
if the remaining group just permutes the arguments. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Moving
open Gluing Module
universe u v w i
variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
  {V : Type v} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]

variable {b : ℕ} {E : AddSubgroup V}

variable {P : Type w} [Group P]
open Short

theorem zero_if_generators {f : P → ZMod p} (law : Homogeneous f) {L : List P}
    (gen : groupOf L = ⊤) (h : ∀ i, f (L.get i) = 0) : ∀ a, f a = 0 := by
  have one : f 1 = 0 := by
    have e := law 1 1
    rw [one_mul] at e
    exact (add_left_cancel ((add_zero _).trans e)).symm
  intro a
  have m : a ∈ groupOf L := gen.symm ▸ Subgroup.mem_top _
  induction m using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (show x ∈ L from hx)
    exact h _
  | one => exact one
  | mul x y _ _ hx hy => rw [law,hx,hy,zero_add]
  | inv x _ hx =>
    have t := law x x⁻¹
    rwa [mul_inv_cancel,one,hx,zero_add,eq_comm] at t

theorem read_characters [Finite P] (hp : IsPGroup p P) (cap : Nat.card P ≤ b)
    (f : P → V →ₗ[ZMod p] ZMod p) (stable : InvariantUnder G E)
    (law : ∀ x ∈ E, Homogeneous (fun a => f a x))
    (proper : ∃ x ∈ E, ∃ a, f a x ≠ 0)
    (keep : ∀ (g : G), ∀ x ∈ E, (∀ a, f a x = 0) → ∀ a, f a (g • x) = 0) :
    Layer G b E := by
  obtain ⟨L,gen,low⟩ := p_generators hp
  have test (x : V) (hx : x ∈ E) : (∀ i, f (L.get i) x = 0) → ∀ a, f a x = 0 :=
    zero_if_generators (law x hx) gen
  apply measure (fun i => f (L.get i)) stable
  · obtain ⟨x,hx,a,k⟩ := proper
    exact ⟨x,hx,Classical.byContradiction fun t => k (test x hx (fun i => Classical.byContradiction fun n => t ⟨i,n⟩) a)⟩
  · exact fun g x hx z i => keep g x hx (test x hx z) _
  rw [Nat.card_fin]
  exact low.trans cap

end QIso.Moving
