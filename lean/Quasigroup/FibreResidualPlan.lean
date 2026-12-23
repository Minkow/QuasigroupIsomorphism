import Quasigroup.FibreResidualSolver
import Quasigroup.PrimePlan
import Quasigroup.SolublePolicy

/-! A prepared prime-field solver needs exactly the triple differences of the residual action. The small-screen assertion of a prepared solver is kept separate from this module-specific test. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreResidual
open Glue Glue.Active Gluing Equiv Short Schreier Finset Module
universe u
variable {I J H G : Type u} [Group H] [Group G] {π : H →* G}
    {p : ℕ} [Fact p.Prime] {E : I → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module (ZMod p) (E i)] {N : Kernel E π} {strip : J → Finset I}
    {L : Rows (ZMod p) E strip} (U : Laws N L) (S : Slots N p)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000

open Laws

variable [DecidableEq I] [DecidableEq J] (d : ℕ)

open FibreWindow Tensor
variable [Finite G] {U S d} {w : Space L.D} (s : Stage U S d w)

variable [Fintype J] [∀ i, Finite (E i)] {a : ℕ}

def Test (U : Laws N L) (S : Slots N p) (d : ℕ) (t : Fin 3 → U.answer S d) :=
  (U.representation S d (t 0) - 1) * (U.representation S d (t 1) - 1) *
    (U.representation S d (t 2) - 1) = 0

omit [Finite G] [Fintype J] [∀ i, Finite (E i)] in
theorem test_iff (t : Fin 3 → U.answer S d) :
    letI := effect U S d
    Test U S d t ↔ wordAct (Rest L d) t [0,1,2] = 0 := by
  letI := effect U S d
  constructor
  · intro h
    exact AddMonoidHom.ext fun x => DFunLike.congr_fun h x
  intro h
  exact LinearMap.ext fun x => DFunLike.congr_fun h x

def answer (r : Adic.Prepared (perm U S d) p a) (pass : ∀ t ∈ r.tests, Test U S d t) :
    FibreLeaf.Small s.fibre := by
  letI := effect U S d
  letI := Adic.perm (perm U S d) (ZMod p)
  letI : ∀ j, Finite (L.D j) := fun j => Finite.of_surjective _ (L.legal j).mkQ_surjective
  letI : Finite (Space L.D ⧸ Image L) := Finite.of_surjective _ (Image L).mkQ_surjective
  letI : Finite (Rest L d) := Finite.of_injective (fun y : Rest L d => y.val) Subtype.val_injective
  exact solve s (r.solve (sectionMap U S d) fun t h => (test_iff t).mp (pass t h))

def soluble {member : (U.answer S d) → List (U.answer S d) → Bool}
    (ok : ∀ g T, member g T = true ↔ g ∈ groupOf T)
    (h : IsSolvable (perm U S d).range) : FibreLeaf.Small s.fibre :=
  answer s (Mixed.prepared ok (perm U S d) le_rfl h p 0) (by intro _ m; exact m.elim)

end QIso.FibreResidual

