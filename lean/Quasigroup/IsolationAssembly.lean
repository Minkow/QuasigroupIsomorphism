import Quasigroup.IsolationFlatten
import Quasigroup.CoverEndpoint

/-! The input conditions are coordinatewise. Full projection, solubility of the new kernel and the class bounds on the covering groups are conclusions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Isolation
open Subgroup Separation Cross
universe u v w z
variable {G : Type u} [Group G] {W : Type u} [Group W] {π : G →* W}
    {H U : Subgroup G} {p l a b : ℕ}
variable {I : Type u} {J : I → Type u} {C : ∀ i, J i → Type u}
    [∀ i j, Group (C i j)] (B : ∀ i, Projection G (∀ j, C i j))
variable {L : Sigma J → Type u} [∀ k, Group (L k)]
    {z : ∀ k, L k →* C k.1 k.2} {A : Finset ℕ} {r : I → ℕ}

structure Assembly (r : I → ℕ) (A : Finset ℕ) (a b : ℕ) (z : ∀ k, L k →* C k.1 k.2) : Prop where
  start : IsSolvable (original B)
  pieces : ∀ i, IsSolvable (B i).q.ker
  separate : ∀ i j, i ≠ j → Nat.Coprime (r i) (r j)
  degree : ∀ i, (B i).Visible (r i) a
  two : 2 ∈ A
  primes : ∀ i, r i ∈ A ∧ (r i).Prime
  mass : Nat.card G ≤ 2^a
  covers : ∀ k, Function.Surjective (z k)
  tiny : ∀ k, Nat.card (z k).ker ≤ 2
  factors : ∀ k, Nonempty (Cover.Factor (L k) (r k.1) a b)

namespace Assembly
variable {B} (t : Assembly B r A a b z)
include t

theorem one (i : I) (j : J i) : Target (C i j) (r i) a :=
  (of_factor (Classical.choice (t.factors ⟨i,j⟩))).quotient (t.covers ⟨i,j⟩)

variable [∀ i, Fintype (J i)]

theorem independent : Independent B r a :=
  ⟨t.separate,t.degree,fun i => Target.product (t.one i)⟩

variable [Finite G] [Fintype I]

theorem result : Result B := restrict B t.independent t.start t.pieces

theorem soluble : IsSolvable (flat B).ker := flat_soluble B t.result

theorem data : Cover.Data (flat B) z A (fun k => r k.1) a b :=
  ⟨flat_sur B t.result.onto,t.covers,t.tiny,t.two,fun k => t.primes k.1,
    (Nat.card_le_card_of_injective _ (joint B).subtype_injective).trans t.mass,t.factors⟩

variable [∀ k, Finite (L k)]

theorem localInputs : Cover.Local (flat B) z A (fun _ => Corners.classCap b) := by
  haveI := t.soluble
  exact t.data.localInputs

theorem final :
    Endpoint (flat B) a (Cover.Local.lengthCap (Fintype.card (Sigma J) * Corners.classCap b)) A := by
  haveI := t.soluble
  exact t.data.endpoint (t.data.mass.trans_lt (by rw [pow_succ]; have := Nat.two_pow_pos a; omega))

end Assembly

end QIso.Isolation

