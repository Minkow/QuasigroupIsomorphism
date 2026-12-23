import Quasigroup.ExplicitPositionClassical

/-! One statement for a mixture of classical factors. The eventual threshold is chosen before the families, the position action and the residual subgroup. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.ExplicitPosition
open Carry Wiring Wiring.Copies Short Schreier Glue
universe u v w z t r l
variable {I : Type v} {A : I → Axis.{u}} {C : Type w} [Group C]
    {X : Type z} [MulAction C X] {Z : Type t} {d a : ℕ}
attribute [local instance] DiagonalAction.onPoints DiagonalAction.enumeration

open Filter FlagRun

theorem mixed_positions :
    ∀ᶠ d : ℕ in atTop, ∀ {I : Type v} [Fintype I]
      (H : I → Type w) [∀ i, Group (H i)] (A : I → Axis.{u}),
      Nat.card (Tuple A) ≤ 2^d → (Fintype.card I:ℝ) ≤ (d:ℝ)^σ →
      Real.logb 2 (modulus A) ≤ (d:ℝ)^σ →
      ∀ (n : ℕ) (L : ∀ i, Factor.{u,w,z} (H i) (A i) n), (∀ i, (L i).slots ≤ size d) →
      ∀ (U : Type z) [Finite U] [MulAction (∀ i, H i) U], Nat.card U ≤ n →
      ∃ (a : ℕ) (M : Model (∀ i, H i) U A a), a+1 = size d ∧
        (∀ g i, M.rep g i = (L i).rep (g i)) ∧
        Nat.card U * (DiagonalAction.tuples A a).length ≤ Nat.card U * 2^(d*(2*size d)) ∧
        ∀ (r : ∀ i, H i) (S : List (∀ i, H i)) (c e : U → Z), ∃ P : M.Search r S c e d,
          ∀ T D, Model.Result r S c e d (M.nodes r S c e P D) (M.calls r S c e T P D)
            (M.out r S c e T P D) := by
  filter_upwards [room] with d h
  intro I _ H _ A v m t n L u U _ _ small
  let a := size d - 1
  have k : a+1 = size d := Nat.sub_add_cancel h.pos
  have b : Budget A a d := ⟨h,v,m,t,k.le⟩
  let M := (mixed L (a := a) (fun i => (u i).trans_eq k.symm)).useOn small
  refine ⟨a,M,k,fun _ _ => rfl,b.cells,?_⟩
  intro r S c e
  exact ⟨M.build r S c e b,fun T D => M.complete r S c e T _ D b⟩

end QIso.ExplicitPosition

