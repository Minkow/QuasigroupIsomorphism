import Quasigroup.WindowRunCircuit
import Quasigroup.OrbitCoordinates

/-! Compute the prime and the entire selection from a completed scene and four marked directions. The field order is used only for the least prime factor and the uniform bounds. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace QIso.WindowRun
open Finset
universe u v
variable {Ω : Type v} {G : Type u} {p r : ℕ}
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 17200
set_option synthInstance.maxHeartbeats 295000

open Geometry Geometry.Rank Geometry.FSize Geometry.Probe Entropy Entropy.Window
variable {α : Type u} [Fintype α] {X : Type v} [DecidableEq X] [Fintype X]
    {P : Table α} {A : Finset X} {s C M k h : ℕ}
    {G : OrbitData P X C M} (vy : VeblenYoung.{v})

def layout (U : Completion G A s k h) (S : U.F.Seeds)
    (hc : 2 ≤ C) (size : 1000000*(FSize.p h C)^3 ≤ s)
    (enough : 2^60 * wordCost h C ≤ words (FSize.p h C) s) :
    Layout G A s k h vy := by
  have fit := (FSize.ready size).1
  have hs := (FSize.ready size).2.1
  have deep := (FSize.ready size).2.2
  have wide : 10 ≤ 64 := by decide
  let W := S.world vy wide
  let l := S.frame.q.minFac
  have hl : l.Prime := Nat.minFac_prime W.order.ne'
  have dvd : l ∣ S.frame.q := Nat.minFac_dvd _
  have cap := S.order_bound vy wide deep U.line
  have lt := (Nat.le_of_dvd (Nat.zero_lt_of_lt W.order) dvd).trans cap.le
  have gap := S.deficit vy wide fit hs hc U.direction_count.1 U.pairs
  have budget := budget_mono hl.pos lt gap
  have length := (Nat.mul_le_mul_left (2^60) budget).trans enough
  have hm := card_pos.mpr (show A.Nonempty from ⟨_,U.start.property⟩)
  letI : Fact l.Prime := ⟨hl⟩
  let names := (univ : Finset W.Letter).toList
  have all : ∀ a, a ∈ names := by simp [names]
  have len : names.length = Fintype.card W.Letter := by simp [names]
  have h := reliable all (S.room vy wide fit) hs
  have upper := Estimates.letters_above hm cap U.direction_count.2 (S.alphabet_size vy wide)
  exact ⟨U,S,fit,hs,l,hl,dvd,cap,gap,chooseBlock (S.alphabet vy wide fit hs hl dvd)
    all len h hc hm U.live upper (S.seen vy wide) length⟩

theorem same_scene (U : Completion G A s k h) (S : U.F.Seeds)
    (hc : 2 ≤ C) (size : 1000000*(FSize.p h C)^3 ≤ s)
    (enough : 2^60 * wordCost h C ≤ words (FSize.p h C) s) :
    (layout vy U S hc size enough).U = U := rfl

end QIso.WindowRun

