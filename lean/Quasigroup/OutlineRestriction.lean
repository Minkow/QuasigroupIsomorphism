import Quasigroup.OutlinePlace

/-! The local root condition is exactly the stored coset test. A genuine comparison on the embedded table transfers multiplication and unary constraints. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Outline
open Geometry Glue Finset Equiv
universe u v w t
variable {α β γ V W Y : Type u} [Fintype α] [Fintype β] [Fintype γ]
  {P : Table α} {Q : Table β} {R : Table γ}
variable [Add V] [Add W] [Add Y] {A : Profile P V} {B : Profile Q W} {C : Profile R Y}
  {d : A.Names ≃ B.Names} {g : V ≃+ W}
variable {e : α ≃ β} {b : A.Root ≃ B.Root}
variable {D : Gate A.Root B.Root}
open Follow
variable {δ : Type u} [Fintype δ] {M N : Table δ} {H H' : Stage M} {K K' : Stage N}
  {f r : Perm δ}
namespace Place
variable (a : Place A H H') (t : Place B K K') (o : Sheet H K)
variable {a t}

variable {c : Ink δ}
omit [Fintype δ]

theorem Over.gate (u : a.Over t e f) (h : Actual A B e g) :
    h.roots ∈ (a.gate t o).accepts ↔ f ∈ o.data.read.accepts := by
  constructor
  · rintro ⟨p,v,w⟩
    refine o.inside (f := p) ?_ v
    intro x hx
    obtain ⟨y,rfl⟩ := a.hit hx
    exact (w y).trans (u y.val).symm
  exact fun v => ⟨f,v,fun x => u x.val⟩

omit [Fintype α] [Fintype β] [Add V] [Add W] in
theorem Over.rows (u : a.Over t e f) (iso : P.Iso Q e)
    (tags : ∀ x, c.fit (a.i x) (t.i (e x))) : Rows H' K' c f := by
  constructor
  · ext y
    constructor
    · rintro ⟨x,m,rfl⟩
      obtain ⟨z,rfl⟩ := a.lift m
      rw [u z]
      exact t.mem _
    intro n
    obtain ⟨z,rfl⟩ := t.lift n
    obtain ⟨x,rfl⟩ := e.surjective z
    exact ⟨a.i x,a.mem x,u x⟩
  · intro x i y j
    obtain ⟨v,rfl⟩ := a.lift i
    obtain ⟨w,rfl⟩ := a.lift j
    rw [← a.prod,u,iso,t.prod,u,u]
  intro x i
  obtain ⟨v,rfl⟩ := a.lift i
  rw [u]
  exact tags v

def Enforces (a : Place A H H') (t : Place B K K') (w : Request H'.S) :=
  ∀ f, f ∈ w.here.accepts ↔ ∃ (e : α ≃ β) (g : V ≃+ W), Actual A B e g ∧ a.Over t e f

end Place

end QIso.Outline

