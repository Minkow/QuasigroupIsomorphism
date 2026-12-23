import Quasigroup.WiringPair

/-! Two stars of ordered pairings sharing one edge suffice. Their joint stabilizer is the diagonal copy of the original product, including both signs. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Wiring
open Plot Palette Finset Carry Glue
universe u v w z t
variable {I : Type v} (A : I → Axis.{u}) {Z : Type w} {J : Type z}
  {d T W a n : ℕ} {η ζ : ℝ}
namespace Copies

abbrev Marks (a : ℕ) := (i : I) → (Fin (a+1) → ZMod (A i).p) × (Fin a → ZMod (A i).p)

def marks (x : Points A a) : Marks A a :=
  fun i => (fun k => pair A i 0 k x,fun j => pair A i j.succ 0 x)

theorem invariant (g : Changes A) (x : Points A a) :
    marks A (act (slots A a) (copy A a g) x) = marks A x := by
  funext i
  exact Prod.ext (funext fun k => (pair_test A (copy A a g) i 0 k).mpr rfl x)
    (funext fun j => (pair_test A (copy A a g) i j.succ 0).mpr rfl x)

theorem diagonal (e : Free A a)
    (h : ∀ x, marks A (act (slots A a) e x) = marks A x) :
    e = copy A a (original A e) := by
  have y (i : I) (k : Fin (a+1)) :
      e ((i,true),k) = contragredient (A i) (e ((i,false),0)) :=
    (pair_test A e i 0 k).mp fun x => congrFun (congrArg Prod.fst (congrFun (h x) i)) k
  funext j
  obtain ⟨⟨i,b⟩,r⟩ := j
  cases b with
  | true => exact y i r
  | false =>
    change e ((i,false),r) = e ((i,false),0)
    cases r using Fin.cases with
    | zero => rfl
    | succ k =>
      have z := (pair_test A e i k.succ 0).mp
        (fun x => congrFun (congrArg Prod.snd (congrFun (h x) i)) k)
      exact contra_injective (A i) (z.symm.trans (y i 0))

theorem stabilizer (e : Free A a) :
    (∀ x, marks A (act (slots A a) e x) = marks A x) ↔ e ∈ (copy A a).range := by
  constructor
  · exact fun h => ⟨original A e,(diagonal A e h).symm⟩
  rintro ⟨g,rfl⟩
  exact invariant A g

end Copies
end QIso.Wiring

