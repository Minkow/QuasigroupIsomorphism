import Quasigroup.WiringCopies

/-! An ordered pairing between any two opposite copies can be tested on the full tuple space. Its two inputs are independently assignable. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Wiring
open Plot Palette Finset Carry Glue
universe u v w z t
variable {I : Type v} (A : I → Axis.{u}) {Z : Type w} {J : Type z}
  {d T W a n : ℕ} {η ζ : ℝ}
namespace Copies

theorem contra_injective (B : Axis.{u}) : Function.Injective (contragredient B) := by
  intro g h e
  apply AddEquiv.ext
  intro x
  apply Doubling.separates (p := B.p)
  intro f
  obtain ⟨q,hq⟩ := (contragredient B g).surjective f
  change value B (g x) f = value B (h x) f
  rw [← hq,evaluate,e,evaluate]

def pair (i : I) (j k : Fin (a+1)) (x : Points A a) :=
  value (A i) (x ((i,false),j)) (x ((i,true),k))

theorem independent (i : I) (j k : Fin (a+1)) (v : (A i).V) (f : (dual (A i)).V) :
    ∃ x : Points A a, x ((i,false),j) = v ∧ x ((i,true),k) = f := by
  let b : Place I a := ((i,false),j)
  let c : Place I a := ((i,true),k)
  let y : Points A a := Pi.single b v
  let x : Points A a := Function.update y c f
  have e : b ≠ c := by simp [b,c]
  refine ⟨x,?_,Function.update_self c f y⟩
  exact (Function.update_of_ne e f y).trans (Pi.single_eq_same (M := fun j => (slots A a j).V) b v)

theorem pair_test (e : Free A a) (i : I) (j k : Fin (a+1)) :
    (∀ x, pair A i j k (act (slots A a) e x) = pair A i j k x) ↔
      e ((i,true),k) = contragredient (A i) (e ((i,false),j)) := by
  constructor
  · intro h
    apply determines
    intro v f
    obtain ⟨x,rfl,rfl⟩ := independent A i j k v f
    exact h x
  intro h x
  change value (A i) (e ((i,false),j) (x ((i,false),j))) (e ((i,true),k) (x ((i,true),k))) = _
  rw [h]
  exact evaluate _ _ _ _

end Copies
end QIso.Wiring

