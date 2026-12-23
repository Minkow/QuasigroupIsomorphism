import Quasigroup.WindowRunEntries
import Quasigroup.WindowRunTheorem

/-! A separately auditable list of reserved slots. Initial pair comparisons, the two word lists, every translated vector and the final scan over names all have a slot. A slot is a count of entries, with no assumption on the time of a rank query. -/
set_option autoImplicit false
namespace QIso.WindowRun
open Finset
universe u v
variable {Ω : Type v} {G : Type u} {p r : ℕ}
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 17200
set_option synthInstance.maxHeartbeats 295000

open Entropy Entropy.Window

variable {N n z : ℕ}

def volume (N p r : ℕ) :=
  (N+1)^r + (N+1)^(8*r) + (N*N)*(N+1)^2 + allotment N p r

def priceSlots (N p r : ℕ) :=
  let d := (N+1)^r
  let e := (N+1)^(8*r)
  let t := steps N r * ((N*N)^r)
  (t * (d + 4*N*N) + allotment N p r * (d+1)) * e

def originSlots (n N r : ℕ) :=
  let d := (N+1)^r
  let e := (N+1)^(8*r)
  (2*N+1) * n * d * N * (d*e+1)

def slots (n N p r : ℕ) :=
  let v := volume N p r + priceSlots N p r + originSlots n N r
  v * (2 + (16*r+4) * (N+1))

theorem compiled (F : Type u) [DecidableEq F] [Fintype F] [Nonempty F]
    {s : ℕ} {R : Words.Rules F s} [Fact p.Prime] (A : Words.Alphabet R p)
    {names : List F} (all : ∀ a, a ∈ names) (len : names.length = Fintype.card F)
    {test : Words.Form F p → Words.Form F p → Bool} (valid : AgreesOn A.window s test)
    (fit : 2^60 * budget p R.gap ≤ s) :
    let B := bound names test
    let D := data B names test
    D.words.length + D.extended.length + (names.length*names.length) *
      (dictionary p 2 names).length + D.input.translations ≤ volume names.length p B := by
  have room := (Words.Alphabet.ample fit).2
  have span := (Words.Alphabet.ample fit).1
  rw [bound_eq A all (by omega) valid len]
  let b := limit p R.gap
  let D := data b names test
  have h := entries (sound A all len valid room) (competition A fit)
    (Words.exponent (A := F) (p := p)) (dictionary_length p b names)
  change (dictionary p b names).length + (dictionary p (8*b) names).length +
    _ + D.input.translations ≤ volume names.length p b
  rw [volume,dictionary_length,dictionary_length,dictionary_length]
  exact Nat.add_le_add_left h _

end QIso.WindowRun

