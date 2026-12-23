import Quasigroup.FlagShearEnd

/-! Only an inclusion is needed for exits. Exact answers are pulled through the whole quotient, including its kernel, before the layer corrections are applied. -/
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

def accepts : Changes B → Prop :=
  letI := induced π q.onto q.route.last q.route.fixed
  ScalarOrbit.Matches q.route.last.source q.route.last.target

def imageSet (π : G →* Changes B) (b : Board G) := fun j => ∃ g, b.Match g ∧ π g = j

theorem covers {y : Changes B} (m : imageSet π b y) : q.accepts y := by
  obtain ⟨g,u,rfl⟩ := m
  exact (as_quotient π q.onto q.route.last q.route.fixed g).mp (q.forward _ u)

theorem refine (a : Refine B d η ζ q.accepts) : Refine B d η ζ (imageSet π b) := by
  obtain ⟨j,h⟩ := a
  have s (f) (m : images B (imageSet π b) j f) : images B q.accepts j f := by
    obtain ⟨g,u,rfl⟩ := m
    exact ⟨g,q.covers u,rfl⟩
  refine ⟨j,?_⟩
  rcases h with ⟨c,x,L,m,i,y,h,e,l⟩|⟨L,M,i,j,h,e,l⟩
  · exact Or.inl ⟨c,x,L,m,i,y,h,e,fun f v => l _ (s f v)⟩
  exact Or.inr ⟨L,M,i,j,h,e,fun f v => l _ (s f v)⟩

variable [Finite G]

def restore {r : State (Changes B)} (ok : (reply r).Correct q.accepts)
    (a : q.route.need) : b.Answer :=
  q.route.restore a ⟨_,FlagShear.last π q.onto q.K q.exact q.route.last q.route.fixed ok⟩

omit [Finite G] in
theorem before_restore {r : State (Changes B)} {g : G} {L : List G}
    (size : Nat.card G ≤ 2^(d^2))
    (short : ∀ u T, r = some (u,T) → T.length ≤ d^2)
    (a : (FlagShear.lift π q.onto q.K).pull r = some (g,L)) : L.length ≤ 2*d^2 := by
  obtain ⟨u,T,h,e⟩ := Sims.Lifter.size _ a
  have v := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (q.short.trans size)
  change L.length = q.K.length + T.length at e
  have s := short u T h
  omega

end EndStage

end QIso.FlagShear

