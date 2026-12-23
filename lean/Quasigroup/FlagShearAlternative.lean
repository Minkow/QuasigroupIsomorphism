import Quasigroup.FlagShearTransfer

/-! A common-diagonal computation suffices after removing the shears. Record the actual program rather than just existence of some solution coset. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagShear
open Carry Wiring Shifts Short Schreier
universe u v w z
variable {G : Type u} [Group G] {I : Type v} {A : I → Axis.{w}} {ρ : G →* Changes A}
  {h s t n d : ℕ}
variable {J : Type z} {B : J → Axis.{w}} {π : G →* Changes B} {b : Board G}
  {T W a : ℕ} {η ζ ξ : ℝ}
open Wiring.Copies DiagonalAction Numbering.Paper
namespace EndStage
variable (q : EndStage b π n t)

variable [Fintype J]

structure Direct (T d a : ℕ) (η : ℝ) where
  menu : Delta B → Program B a
  plan : letI := induced π q.onto q.route.last q.route.fixed
    Plan B q.route.last.source q.route.last.target T d n a (lengthCap η) menu
  exact : (reply (solve B n menu)).Correct q.accepts
  small : ∀ u L, solve B n menu = some (u,L) → L.length ≤ d^2

theorem alternative (support : Space B q.route.last.degree a ξ)
    (good : Restriction.Enough d) (v : Panel.Range W T d η ζ)
    (len : Fintype.card J * 2 * (a+1) ≤ T)
    (size : Bound B W d n η) (base : n ≤ 2^T) (sq : Squarefree n)
    (card : Nat.card (Tuple B) ≤ 2^d) :
    Refine B d η ζ (imageSet π b) ∨ Nonempty (q.Direct T d a η) := by
  letI := induced π q.onto q.route.last q.route.fixed
  rcases DiagonalAction.complete B q.route.last.source q.route.last.target support
    good v len size base sq card with r|⟨U,p,_,_,ok,h⟩
  · exact Or.inl (q.refine r)
  exact Or.inr ⟨⟨U,p,ok,h⟩⟩

variable [Finite G]

def answer (r : q.Direct T d a η) (data : q.route.need) : State G :=
  (q.restore r.exact data).val

theorem answer_ok (r : q.Direct T d a η) (data : q.route.need) :
    (reply (q.answer r data)).Correct b.Match :=
  (q.restore r.exact data).property

def reference (r : q.Direct T d a η) : b.Answer := q.restore r.exact q.route.slow

end EndStage

end QIso.FlagShear

