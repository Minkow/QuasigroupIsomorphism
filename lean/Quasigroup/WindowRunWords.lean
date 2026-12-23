import Quasigroup.WindowRunResult
import Quasigroup.WordScan

/-! Spell forms in the supplied order. For each length k, padding by an extra symbol includes all shorter words without having to choose representatives. -/
set_option autoImplicit false
namespace QIso.WindowRun
open Finset
universe u v
variable {Ω : Type v} {G : Type u} {p r : ℕ}
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 17200
set_option synthInstance.maxHeartbeats 295000

open Entropy Entropy.Window
open Words
variable {A : Type u} {s : ℕ} {R : Rules A s}
variable [DecidableEq A]

def single (p : ℕ) (a : A) : Form A p := fun b => if b = a then 1 else 0

def token (p : ℕ) : Option A → Form A p
  | none => 0
  | some a => single p a

def spell (p : ℕ) (v : Fin r → Option A) := ∑ i, token p (v i)

def dictionary (p r : ℕ) (names : List A) :=
  (Numbering.words (none :: names.map some) r).map (spell p)

theorem single_eq (p : ℕ) : single (A := A) p = unit p := by
  funext a b
  by_cases h : b = a <;> simp [single,unit,Pi.single_apply,h]

theorem spell_eq (p : ℕ) (v : Fin r → Option A) :
    spell p v = Alphabet.spelling p v := by
  apply Finset.sum_congr rfl
  intro i _
  cases v i <;> simp [token,Alphabet.letter,single_eq]

theorem dictionary_length (p r : ℕ) (names : List A) :
    (dictionary p r names).length = (names.length+1)^r := by
  simp [dictionary,Numbering.word_count]

theorem covers [Fintype A] [Fact p.Prime] (F : Words.Alphabet R p)
    {names : List A} (all : ∀ a, a ∈ names) (hr : r ≤ s) :
    Dictionary F.window r (dictionary p r names) := by
  constructor
  · intro a ha
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
    rw [spell_eq]
    exact F.spelling_short v
  intro a ha
  have h : F.window.view a ∈ F.window.shortValues r := ⟨_,ha,rfl⟩
  rw [F.scan hr] at h
  obtain ⟨v,hv⟩ := h
  refine ⟨spell p v,List.mem_map.mpr ⟨v,Numbering.all_words ?_ v,rfl⟩,by rw [spell_eq]; exact hv⟩
  rintro (_|b) <;> simp [all]

end QIso.WindowRun

