import Quasigroup.WindowRunNormalize

/-! Raw data consist of the names, two finite word lists and a Boolean equality routine. The longer list labels sums. The shorter one supplies representatives in the output. -/
set_option autoImplicit false
namespace QIso.WindowRun
open Finset
universe u v
variable {Ω : Type v} {G : Type u} {p r : ℕ}
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 17200
set_option synthInstance.maxHeartbeats 295000

open Entropy Entropy.Window
variable [AddCommGroup G] {W : Window G} {C : Finset G}
variable [Fintype Ω] [NeZero p] {X : Ω → G}

structure Data (Ω : Type v) (G : Type u) (p r : ℕ) where
  names : List Ω
  letters : Ω → G
  words : List G
  extended : List G
  test : G → G → Bool

namespace Data
variable (D : Data Ω G p r)

def input := arithmetic p r D.names D.words (label D.extended D.test) D.letters

structure Sound (D : Data Ω G p r) (W : Window G) (X : Ω → G) : Prop where
  names : ∀ x, x ∈ D.names
  count : D.names.length = Fintype.card Ω
  letters : D.letters = X
  words : Dictionary W r D.words
  extended : Dictionary W (8*r) D.extended
  valid : AgreesOn W (8*r) D.test

variable {D}
namespace Sound
variable (d : Sound D W X) (room : 4*r ≤ W.radius)

omit [NeZero p] in
include d room in
theorem local_view : Local W r (label D.extended D.test) :=
  ⟨room,fun hx hy => d.extended.equal d.valid hx hy⟩

abbrev normalized (d : Sound D W X) (room : 4*r ≤ W.radius) :=
  (d.local_view room).window

theorem represents (hP : ∀ x : G, p • x = 0) :
    Models D.input (d.normalized room) X hP := by
  rw [input,d.letters]
  have a := (d.local_view room).agrees
  exact models (d.normalized room) X hP d.names d.count d.words.short
    (a.dictionary d.words.short d.words.hit)

end Sound
end Data

end QIso.WindowRun

