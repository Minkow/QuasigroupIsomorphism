import Quasigroup.FibreWindowGrid
import Quasigroup.FibreArchiveImage
import Quasigroup.FibreArchiveBasic

/-! Take the actual image as ambient group. The stabilizer quotient still maps into this image. The section on the image is supplied by the base display. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreWindow
open Glue Glue.Active Gluing Equiv Short Schreier Finset
universe u
variable {I J H G : Type u} [Group H] [Group G] {π : H →* G}
    {p : ℕ} [Fact p.Prime] {E : I → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module (ZMod p) (E i)] {N : Kernel E π} {strip : J → Finset I}
    {L : Rows (ZMod p) E strip} (U : Laws N L) (S : Slots N p)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000

variable [DecidableEq I] {d : ℕ} {R : Finset I}
open FibreArchive

def down (R : Finset I) : S.Over R →* π.range :=
  (S.base R).codRestrict _ fun q => by
    obtain ⟨s,rfl⟩ := QuotientGroup.mk'_surjective (S.hidden R) q
    exact ⟨s.val,rfl⟩

theorem down_proj (g : S.stabilizer R) :
    down S R (S.proj R g) = π.rangeRestrict g.val := rfl

structure Lift (π : H →* G) where
  up : π.range → H
  right : ∀ y, π.rangeRestrict (up y) = y
  pull : List π.range → List H
  exact_pull : ∀ L, groupOf (pull L) = (groupOf L).comap π.rangeRestrict

open Family FibrePass
variable {α O T : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C : Call V a b O}

def realLift (t : Input C T n k) (A : FibreAction.Display C) : Lift C.proj :=
  let f := FibreArchive.image t A (Source.start C)
  ⟨f.up,f.right,f.pull,f.generates⟩

end QIso.FibreWindow

