import Quasigroup.WiringDual

/-! One copy per occurrence of a signed type suffices. The copies used in pairing marks may carry table inputs too. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Wiring
open Plot Palette Finset Carry Glue
universe u v w z t
variable {I : Type v} (A : I → Axis.{u}) {Z : Type w} {J : Type z}
  {d T W a n : ℕ} {η ζ : ℝ}
namespace Copies

abbrev Label (I : Type v) := I × Bool
abbrev Place (I : Type v) (a : ℕ) := Label I × Fin (a+1)

def axis (t : Label I) := oriented (A t.1) t.2

def slots (a : ℕ) (j : Place I a) := axis A j.1

abbrev Points (a : ℕ) := Tuple (slots A a)
abbrev Free (a : ℕ) := Changes (slots A a)

def copy (a : ℕ) : Changes A →* Free A a where
  toFun g j := orientedAction (A j.1.1) j.1.2 (g j.1.1)
  map_one' := funext fun j => map_one (orientedAction _ j.1.2)
  map_mul' _ _ := funext fun j => map_mul (orientedAction _ j.1.2) _ _

def original (e : Free A a) : Changes A := fun i => e ((i,false),0)

theorem original_copy (a : ℕ) (g : Changes A) : original A (copy A a g) = g := rfl

theorem faithful (a : ℕ) : Function.Injective (copy A a) :=
  fun _ _ h => congrArg (original A) h

theorem slots_bound (a : ℕ) (size : Bound A W d n η) : Bound (slots A a) W d n η := by
  rintro ⟨⟨i,b⟩,r⟩
  change (oriented (A i) b).p ≤ _ ∧ (oriented (A i) b).p ∣ n ∧
    _ ≤ (Nat.card (oriented (A i) b).V : ℝ) ∧ Nat.card (oriented (A i) b).V ≤ _
  rw [characteristic,order]
  exact size i

theorem count [Fintype I] :
    Fintype.card (Place I a) = Fintype.card I * 2 * (a+1) := by
  simp [Place,Label]

end Copies
end QIso.Wiring

