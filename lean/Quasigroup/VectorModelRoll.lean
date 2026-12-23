import Quasigroup.VectorModelBoard

/-! For a fixed group element, compute the image and offset of each row once before processing signed tuples. -/
set_option autoImplicit false
namespace QIso.VectorModel
open Shifts Short FlagScan
universe u v w t r l
variable {G : Type u} [Group G] {I : Type v} {R : Type w} [AddCommGroup R]
    {S : List G} {e : G → I → R} {ρ : G →* Equiv.Perm I}
set_option maxHeartbeats 720000

variable {A : Type t} [AddCommGroup A]
    {K : Type l} {D : K → Type r} [∀ k, AddCommGroup (D k)]

variable (O : Deck I) (P : Action G I A R) (φ : ∀ k, R →+ D k)
    (g : G)

def moved (g : G) (i : I) := (P.perm g i,P.offset g i)

def roll (T : I → I × R) (h : T = moved P g) : P.Points φ → P.Points φ
  | .inl i => .inl (T i).1
  | .inr ⟨k,⟨e,m⟩,y⟩ =>
    let v := mapEight (fun i => (T i).1) e
    have ok : delta (P.reduce (φ k)).L v = 0 := by
      subst T
      exact ((P.reduce (φ k)).reindex g ⟨e,m⟩).property
    .inr ⟨k,⟨v,ok⟩,y + delta (fun i => φ k (T i).2) e⟩

theorem roll_eq (T : I → I × R) (h : T = moved P g) (x : P.Points φ) :
    roll P φ g T h x = g • x := by
  subst T
  rcases x with i|⟨k,⟨e,m⟩,y⟩ <;> rfl

end QIso.VectorModel

