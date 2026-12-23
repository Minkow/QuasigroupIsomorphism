import Quasigroup.FibreResidualPlan
import Quasigroup.FibreResidualCheck
import Quasigroup.ResidualScanTest

/-! Test the actual linear image. A nonsoluble permutation action on the surrounding row module can induce a soluble action on its residual subquotient. -/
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

open FibreWindow Elimination
variable [Fintype I] [Fintype J] [DecidableEq I] [∀ i, Finite (E i)]
    {d : ℕ}

open Tensor
variable [DecidableEq J] (P : Lift π)

variable [Finite G] {U S} {w : Space L.D} (s : Stage U S d w)
    {member : (U.answer S d) → List (U.answer S d) → Bool}
    (ok : ∀ g T, member g T = true ↔ g ∈ groupOf T) {a : ℕ}

omit [Finite G] [Fintype I] [Fintype J] [∀ i, Finite (E i)] in
theorem linear_one (g : U.answer S d) :
    letI := effect U S d
    additiveRep (U.answer S d) (Rest L d) g = 1 ↔ U.representation S d g = 1 := by
  letI := effect U S d
  constructor
  · intro h
    exact LinearMap.ext fun x => DFunLike.congr_fun (congrArg Units.val h) x
  intro h
  exact Units.ext (AddMonoidHom.ext fun x => DFunLike.congr_fun h x)

def easy (U : Laws N L) (S : Slots N p) (d : ℕ) :=
  letI := effect U S d
  IsSolvable (Mixed.Image (U.answer S d) (Rest L d))

def verify (member : (U.answer S d) → List (U.answer S d) → Bool) (a : ℕ) :=
  (ResidualScan.list member (keys s) a).all (trivial U S P)

include ok in
theorem verify_iff (mass : Nat.card (U.answer S d) ≤ 2^a) :
    verify P s member a = true ↔ easy U S d := by
  letI := effect U S d
  have h := ResidualScan.generates ok mass (generates s)
  rw [verify,List.all_eq_true,easy,Mixed.Image,ResidualScan.by_list _ mass h]
  exact forall_congr' fun g => forall_congr' fun _ => (trivial_iff U S P g).trans (linear_one g).symm

omit [Fintype I] in
def low (ok : ∀ g T, member g T = true ↔ g ∈ groupOf T) (sol : easy U S d) :
    FibreLeaf.Small s.fibre := by
  letI := effect U S d
  letI := Adic.perm (perm U S d) (ZMod p)
  letI : ∀ j, Finite (L.D j) := fun j => Finite.of_surjective _ (L.legal j).mkQ_surjective
  letI : Finite (Space L.D ⧸ Image L) := Finite.of_surjective _ (Image L).mkQ_surjective
  letI : Finite (Rest L d) := Finite.of_injective (fun y : Rest L d => y.val) Subtype.val_injective
  let R := sectionMap U S d
  have e := (Soluble.Linear.permutation (perm U S d) (ZMod p) le_rfl).section_of R
  exact solve s (Mixed.affine (Mixed.prime_killed (perm U S d) R) e sol ok)

end QIso.FibreResidual

