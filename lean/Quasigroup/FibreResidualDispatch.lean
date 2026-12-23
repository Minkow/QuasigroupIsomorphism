import Quasigroup.FibreResidualDerived
import Quasigroup.FibreResidualBill
import Quasigroup.FibreResidualTriple
import Quasigroup.FibreResidualWidth
import Quasigroup.FibreResidualDeck
import Quasigroup.FibreGridReturn

/-! Sift in the projected group and test the induced linear image. The exceptional method is invoked only if this image is nonsoluble. -/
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

open FibreAction
variable {b : ℕ} (A : Board G) (base : A.Based)

def inside (g : U.answer S d) (L : List (U.answer S d)) : Bool :=
  FibreLink.member A g.val (L.map (U.answer S d).subtype)

include base in
omit [Fintype I] [Fintype J] [∀ i, Finite (E i)] [Finite G] in
theorem inside_iff (g : U.answer S d) (T : List (U.answer S d)) :
    inside A g T = true ↔ g ∈ groupOf T :=
  Sims.member_subtype (FibreLink.member_iff A base) _ _ _

def last (b : ℕ) := ResidualScan.list (inside A) (keys s) b

include base in
omit [Fintype I] [Fintype J] [∀ i, Finite (E i)] in
theorem last_size (bound : Nat.card (U.answer S d) ≤ 2^b) : (last s A b).length ≤ b :=
  ResidualScan.length (inside_iff A base) bound _

def hard (U : Laws N L) (S : Slots N p) (d : ℕ) := ¬easy U S d

def dispatch (base : A.Based) (mass : Nat.card (U.answer S d) ≤ 2^b)
    {price : ℝ} (one : 1 ≤ price) (other : hard U S d → FibreGrid.Reply s.fibre price) :
    FibreGrid.Reply s.fibre price :=
  if h : verify P s (inside A) b = true then
    ⟨low s (inside_iff A base) ((verify_iff P s (inside_iff A base) mass).mp h),1,by simpa using one⟩
  else other (mt (verify_iff P s (inside_iff A base) mass).mpr h)

omit [Fintype I] [Fintype J] [∀ i, Finite (E i)] [Finite G] in
theorem not_soluble (h : hard U S d) : ¬ IsSolvable (perm U S d).range := by
  letI := effect U S d
  exact fun e => h (Mixed.section_soluble _ e (sectionMap U S d))

end QIso.FibreResidual

