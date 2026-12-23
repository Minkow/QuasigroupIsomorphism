import Quasigroup.NumberWords
import Quasigroup.WindowCharge

/-! An executable local search on finite codes. The supplied list names the positions and the dictionary lists short representatives. The operations may identify distinct words. No enumeration of the ambient group or its subsets occurs in these definitions. -/
set_option autoImplicit false
namespace QIso.WindowRun
open Finset
universe u v
variable {Ω : Type v} {G : Type u} {p r : ℕ}
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 17200
set_option synthInstance.maxHeartbeats 295000

abbrev Request (Ω : Type v) (r : ℕ) := Fin r → Ω × Ω
abbrev Scalars (p r : ℕ) := Fin r → ZMod p

structure Input (Ω : Type v) (G : Type u) (p r : ℕ) where
  names : List Ω
  zero : G
  dictionary : List G
  view : G → G
  difference : Ω → Ω → G
  translate : G → Request Ω r → Scalars p r → G

namespace Input
variable (T : Input Ω G p r)

def queries := Numbering.words (T.names.product T.names) r

variable [DecidableEq G]

def short := (T.dictionary.map T.view).toFinset

def lift (a : G) := (T.dictionary.find? (fun x => decide (T.view x = a))).getD T.zero

variable [NeZero p]

def generated (C : Finset G) (v : Request Ω r) :=
  (C ×ˢ (univ : Finset (Scalars p r))).image fun t => T.translate (T.lift t.1) v t.2

def admissible (C D : Finset G) : Bool :=
  decide (D ⊆ T.short ∧ D.card ≤ 2^r*C.card)

def options (C : Finset G) := (T.queries.map (T.generated C)).filter (T.admissible C)

variable [Fintype Ω]

def fibre (C : Finset G) (a : Ω) := univ.filter (fun b => T.difference a b ∈ C)

def denominator (C : Finset G) := ∏ a : Ω, (T.fibre C a).card ^ 2

def leq (C D : Finset G) : Bool :=
  decide (C.card ^ Fintype.card Ω * T.denominator D ≤
    D.card ^ Fintype.card Ω * T.denominator C)

def prefer (C D : Finset G) : Bool := T.leq C D && (!T.leq D C || D.card ≤ C.card)

def best (C : Finset G) : List (Finset G) → Finset G
  | [] => C
  | D::L => best (if T.prefer C D then C else D) L

def step (C : Finset G) := T.best C (T.options C)
def start : Finset G := {T.view T.zero}
def run (n : ℕ) := T.step^[n] T.start

end Input

end QIso.WindowRun

