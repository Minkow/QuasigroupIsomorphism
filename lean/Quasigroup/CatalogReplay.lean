import Quasigroup.CatalogCompute

/-! On any successful scan the executable list contains a simultaneous answer for every pair of changes of basis respecting the individual offers. The bound uses the lengths actually supplied. -/
set_option autoImplicit false
namespace QIso.Catalog
open Finset
universe u v w i j a b c s t
variable {Ω : Type u} {J : Type v} {A : Type w} {B : Type i} {I : Type j}
    {D : J → Ω → Prop} {eval : Ω → A → B} {n m k r : ℕ}
open Numbering Numbering.Paper Cluster
open Shared (result)
variable {X : Type s} [AddCommGroup X] {Y : Type t} [AddCommGroup Y]
  {U : Type a} [AddCommGroup U] {V : Type b} [AddCommGroup V]
  (a : Ω → X ≃+ U) (b : Ω → Y ≃+ V)
  {p d T : ℕ} {η : ℝ}
  {F : Fin n → X →+ Y} {L : X →+ Y}
variable [Fact p.Prime] [Module (ZMod p) Y] [Module (ZMod p) V]
    [Fintype X] [DecidableEq Y]
    {M : List (X →+ Y)} {ks : List (ZMod p)} {R : ℕ}
attribute [local instance] Interpolate.homEq

variable (offer : (X →+ Y) → List (U →+ V)) (S : List ((X →+ Y) → U →+ V))
    (h : ∀ x, x ∈ ks) (z : 1 ≤ R) (w : replay ks M r R offer = some S)
include h w

theorem replay_count (small : ∀ L ∈ M, (offer L).length ≤ 2^k) :
    S.length ≤ 2^(k*r) := by
  have t := scan_ok h M r R
  unfold replay at w
  cases l : scan ks M r R with
  | low _ _ _ | full _ _ => simp [l] at w
  | basis n F =>
    rw [l] at t w
    obtain ⟨u,m,_,_⟩ := t
    cases Option.some.inj w
    rw [List.length_map]
    refine (choices_length _ (fun i => small _ (m i))).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ u.le)

include z in
theorem replay_cover (x : X ≃+ U) (y : Y ≃+ V)
    (v : ∀ L ∈ M, act x y L ∈ offer L) :
    ∃ f ∈ S, ∀ L ∈ M, f L = act x y L := by
  have t := scan_ok h M r R
  unfold replay at w
  cases l : scan ks M r R with
  | low _ _ _ | full _ _ => simp [l] at w
  | basis n F =>
    rw [l] at t w
    obtain ⟨_,m,u,s⟩ := t
    cases Option.some.inj w
    refine ⟨rebuild ks F (move x y F),List.mem_map.mpr
      ⟨_,(choice_mem _ _).mpr (fun i => v _ (m i)),rfl⟩,?_⟩
    rw [rebuild_eq h u z]
    exact fun L b => reconstitute (fun _ => x) (fun _ => y) () (s _ b)

end QIso.Catalog

