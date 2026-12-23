import Quasigroup.DoublingTest
import Quasigroup.DoublingRange

/-! One simultaneous congruence instance and a faithful pullback return all solutions of a prime system. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Doubling
open Module Congruence Glue Finset
universe u v w
variable {p : ℕ} [Fact p.Prime] {X : Type u} [AddCommGroup X] [Module (ZMod p) X]

variable [Finite X] (L : List (Test p X))

abbrev Index (L : List (Test p X)) := Option (Fin L.length)

def compile (view : Test p X → Form p X) : Pairing.Forms (ZMod p) (D p X) (Index L)
  | none => E p X
  | some i => view (L.get i)

def accepts (a : AddAut X) := ∀ t ∈ L, Test.valid a t

omit [Fact p.Prime] [Module (ZMod p) X] [Finite X] in
theorem forms : Fintype.card (Index L) = L.length + 1 := by simp [Index]

theorem comparison (a : AddAut X) :
    (J p X).compares (compile L Test.source) (compile L Test.target) (embed p a) ↔ accepts L a := by
  constructor
  · rintro ⟨_,h⟩ t ht
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ht
    exact (Test.compare _ _).mp (h (some i))
  intro h
  refine ⟨isometry a,?_⟩
  rintro (_|i)
  · exact preserves a
  exact (Test.compare _ _).mpr (h _ (L.get_mem _))

theorem inside (g : (End (ZMod p) (D p X))ˣ)
    (h : (J p X).compares (compile L Test.source) (compile L Test.target) g) :
    g ∈ (embed p).range := diagonal g (h.2 none)

def larger : (J p X).Result (compile L Test.source) (compile L Test.target) := by
  letI := finiteD (p := p) (X := X)
  letI : FiniteDimensional (ZMod p) (D p X) := Module.Finite.of_finite
  exact simultaneous _ _ _

def run : Reply (AddAut X) := Reply.pull (embed p) (larger L).val

theorem correct : (run L).Correct (accepts L) := by
  intro a
  rw [← comparison L a]
  exact Reply.pull_correct (embed p) injective (larger L).property (inside L) a

theorem count : (run L).number = (larger L).val.number :=
  Reply.pull_size (embed p) injective (larger L).property (inside L)

end QIso.Doubling

