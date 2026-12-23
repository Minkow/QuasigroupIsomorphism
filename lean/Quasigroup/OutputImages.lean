import Quasigroup.LatinPacked

/-! Export each permutation as an array of zero-based image indices. The encoding is injective, including list order, generator multiplicity and rejection. -/
set_option autoImplicit false
namespace QIso.Output
open Equiv Schreier Latin
variable {n : ℕ} {α : Type} (e : α ≃ Fin n)

abbrev Data := Option (Array ℕ × List (Array ℕ))

def images (g : Perm α) : Array ℕ :=
  Array.ofFn fun i => (e (g (e.symm i))).val

def record (s : State (Perm α)) : Data :=
  s.map fun t => (images e t.1,t.2.map (images e))

theorem at_index (g : Perm α) (x : α) :
    (images e g)[(e x).val]? = some (e (g x)).val := by
  simp [images,(e x).isLt]

theorem unique : Function.Injective (images e) := by
  intro g h a
  apply Equiv.ext
  intro x
  have b := at_index e g x
  rw [a,at_index] at b
  exact e.injective (Fin.ext (Option.some.inj b.symm))

theorem faithful : Function.Injective (record e) := by
  apply Option.map_injective
  rintro ⟨g,L⟩ ⟨h,M⟩ a
  obtain ⟨u,v⟩ := Prod.mk.inj a
  exact congrArg₂ Prod.mk (unique e u) ((unique e).list_map v)

theorem tagged (σ : Roles) (p : Labels (Fin n)) (i : Role) (j : Fin n) :
    (images (Mode.tagged n) (act σ p))[j.val + n*i.val]? =
      some ((p i j).val + n*(σ i).val) :=
  at_index (Mode.tagged n) (act σ p) (i,j)

end QIso.Output

