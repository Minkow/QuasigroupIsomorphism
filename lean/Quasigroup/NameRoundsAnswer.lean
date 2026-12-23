import Quasigroup.NameRoundsFinal

/-! The output records the parameter coset and its induced name bijections. Each of these is an actual match. Rejection certifies absence of any additive parameter. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameRounds
open Equiv Short Schreier Glue Geometry Outline NameLift
universe u v w t
variable {α β V W : Type u} [Fintype α] [Fintype β] {P : Table α} {Q : Table β}
  {A : Profile P V} {B : Profile Q W} {j n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 260000
variable [Add V] [Add W] (A : Profile P V) (B : Profile Q W) (t : V ≃+ W)

structure Hit (n : ℕ) where
  r : Range (AddAut V)
  way : r.Way A.Names B.Names
  short : r.S.length ≤ 6*Clifford.costLog n^2
  sound : ∀ x, ∀ p : r.has x, Match A B (way.map x p) (cross t x)
  full : ∀ x, compatible A B t x → r.has x

inductive Answer (n : ℕ)
  | no (fails : ∀ x, ¬compatible A B t x)
  | yes (u : Hit A B t n)

namespace Hit
variable {A B t} (u : Hit A B t n)

def d := u.way.root
def g := cross t u.r.r
theorem match_root : Match A B u.d u.g := u.sound _ u.r.first

theorem exact (x : AddAut V) (e : A.Names ≃ B.Names) :
    Match A B e (cross t x) ↔ ∃ p : u.r.has x, e = u.way.map x p := by
  constructor
  · intro h
    have p := u.full x ⟨e,h⟩
    exact ⟨p,h.unique (u.sound x p)⟩
  rintro ⟨p,rfl⟩
  exact u.sound x p
end Hit

variable {b : Range (AddAut V)} (r : Pass (compatible A B t) (link A B t) n b)
    [Nonempty V]

def result (s : State (AddAut V))
    (ok : (reply s).Correct ((board A B t r).Good (fun e => ∀ z, color A z = color B (e z))))
    (len : KnownBoard.Compact n s) : Answer A B t n := by
  have q : (reply s).Correct (compatible A B t) :=
    fun x => (iff_color A B t r x).symm.trans (ok x)
  rcases s with _|⟨x,L⟩
  · exact .no (fun y h => (q y).mp h)
  let d : Range (AddAut V) := ⟨x,L⟩
  have keep (y) (v : d.has y) : b.has y := r.stays y ((q y).mpr v)
  refine .yes ⟨d,r.way.restrict keep,len x L rfl,?_,fun y => (q y).mp⟩
  intro y p
  obtain ⟨e,u⟩ := (q y).mpr p
  change Match A B (r.way.map y (keep y p)) _
  rw [determined A B t r u]
  exact u

end QIso.NameRounds

