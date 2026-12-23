import Quasigroup.WiringPattern

/-! A whole family of complete tables lives in one joint color. Repetitions of the same shape and per-table alphabets are allowed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Wiring
open Plot Palette Finset Carry Glue
universe u v w z t
variable {I : Type v} (A : I → Axis.{u}) {Z : Type w} {J : Type z}
  {d T W a n : ℕ} {η ζ : ℝ}
namespace Copies
variable {R : Type t} (P : R → Pattern I a) {C : R → Type w}

abbrev Family (C : R → Type w) := (r : R) → Input A (P r) → C r

variable (F G : Family A P C)

def agrees (g : Changes A) := ∀ r x, G r (change A (P r) g x) = F r x

def colors (x : Points A a) : Marks A a × ((r : R) → C r) :=
  (marks A x,fun r => F r (read A (P r) x))

theorem expands (g : Changes A) : agrees A P F G g ↔
    transport (slots A a) (colors A P F) (copy A a g) (colors A P G) := by
  constructor
  · intro h x
    exact Prod.ext (invariant A g x) (funext fun r => h r (read A (P r) x))
  intro h r x
  have e (y : Points A a) :
      G r (read A (P r) (act (slots A a) (copy A a g) y)) = F r (read A (P r) y) :=
    congrFun (congrArg Prod.snd (h y)) r
  simpa only [changed,recovers] using e (fill A (P r) x)

theorem inside (e : Free A a) (h : transport (slots A a) (colors A P F) e (colors A P G)) :
    e ∈ (copy A a).range :=
  (stabilizer A e).mp (fun x => congrArg Prod.fst (h x))

theorem equivalent (e : Free A a) :
    transport (slots A a) (colors A P F) e (colors A P G) ↔
      e = copy A a (original A e) ∧ agrees A P F G (original A e) := by
  constructor
  · intro h
    obtain ⟨g,rfl⟩ := inside A P F G e h
    exact ⟨rfl,(expands A P F G g).mpr h⟩
  rintro ⟨u,v⟩
  exact u.symm ▸ (expands A P F G _).mp v

end Copies
end QIso.Wiring

