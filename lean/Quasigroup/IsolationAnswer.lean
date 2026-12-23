import Quasigroup.IsolationBranch

/-! A full transporter on the original group from local projection cuts. The output, merge and generator bounds concern concrete lists, independent of the cost of supplied local solvers. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Isolation
open Subgroup Separation Short Schreier Glue Shifts Carry Wiring Wiring.Copies ExplicitPosition
universe u v w z
variable {G : Type u} [Group G] {W : Type u} [Group W] {π : G →* W}
    {H U : Subgroup G} {p l a b : ℕ}
variable {I : Type u} {J : I → Type u} {C : ∀ i, J i → Type u}
    [∀ i j, Group (C i j)] (B : ∀ i, Projection G (∀ j, C i j))
variable {A : Finset ℕ}
variable [Finite G] [Fintype I] [∀ i, Fintype (J i)]
   {B} {D : Board G} {m d n k w : ℕ} {X : Sigma J → Axis.{u}}
   {Y : Type v} [MulAction G Y] [Finite Y] [DecidableEq Y]
   {V : List Y} {S : List G}

namespace Run
variable (R : Run B A X D V S a b m d n k w)

variable (options : ∀ t, R.Data t)

def branches := pack D (R.solve options) R.split (Sims.decides R.degree R.base)

def result : D.Answer :=
  answer D (R.solve options) R.split (Sims.decides R.degree R.base)

def Spec (D : Board G) (q a : ℕ) (v : List (State G)) (s : State G) : Prop :=
  (reply s).Correct D.Match ∧ v.length ≤ q ∧
    (∀ x U, s = some (x,U) → U.length ≤ a) ∧
    (∀ x U, Records.join v = some (x,U) → U.length+1 ≤ q*(a+1))

theorem verified :
    Spec D (∏ i, (B i).cut.index) a (R.branches options) (R.result options).val :=
  ⟨(R.result options).property,count D (R.solve options) R.split (Sims.decides R.degree R.base),
    fun _ _ e => output_length D _ _ (Sims.decides R.degree R.base) R.localData.mass e,
    fun _ _ e => joined_length D _ _ (Sims.decides R.degree R.base) R.localData.mass e⟩

theorem default_answer :
    Spec D (∏ i, (B i).cut.index) a (R.branches R.reference) (R.result R.reference).val ∧
      R.split.keys.length ≤ a := by
  exact ⟨R.verified R.reference,(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (R.split.short.trans R.localData.mass)⟩

end Run
end QIso.Isolation

