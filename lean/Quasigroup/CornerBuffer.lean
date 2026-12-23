import Quasigroup.CornerTransport

/-! One spare site lets two labelled coordinates move without a
negative sign, even if the requested target exchanges them. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Corners
universe u v w
variable {I : Type v} {R : Type u} [Ring R] {C : Type w} [Group C]
    {i j k : I}

variable {z : ℤ} {ρ : C →* R} {s t g : C}
variable {d : I → C}
variable {X : I → I → C}
local notation "P" => projection ρ d z
variable [Fintype I]

variable {B : Frame R I} {S : Submonoid C} {u v l : I}

theorem Fix.mul {x y : R} (f : Fix B x) (g : Fix B y) : Fix B (x*y) :=
  ⟨by rw [←mul_assoc,f.1,g.1],by rw [mul_assoc,g.2,f.2]⟩

theorem Moves.mul {x y : R} (f : Moves B x i j) (g : Moves B y j k) :
    Moves B (y*x) i k := ⟨by rw [←mul_assoc,g.1,f.1],by rw [mul_assoc,f.2,g.2]⟩

def Route (B : Frame R I) (ρ : C →* R) (S : Submonoid C) (i j u v : I) :=
  ∃ g ∈ S, Fix B (ρ g) ∧ Moves B (ρ g) i u ∧ Moves B (ρ g) j v

theorem Route.id (B : Frame R I) (ρ : C →* R) (S : Submonoid C) (i j : I) :
    Route B ρ S i j i j := ⟨1,S.one_mem,by simp [Fix,Moves]⟩

theorem Route.flip (h : Route B ρ S i j u v) : Route B ρ S j i v u := by
  obtain ⟨g,m,f,r,q⟩ := h
  exact ⟨g,m,f,q,r⟩

theorem Route.trans (h : Route B ρ S i j u v) (p : Route B ρ S u v k l) :
    Route B ρ S i j k l := by
  obtain ⟨g,m,f,r,q⟩ := h
  obtain ⟨s,n,t,a,b⟩ := p
  exact ⟨s*g,S.mul_mem n m,by rw [map_mul]; exact ⟨t.mul f,r.mul a,q.mul b⟩⟩

namespace Coordinates
variable (c : Coordinates ρ d z X)
    (words : ∀ i j, i ≠ j → swapWord X i j ∈ S)
include words

theorem once (e : i ≠ k) (f : j ≠ k) : Route c.frame ρ S i k j k := by
  by_cases b : j = i
  · subst j; exact Route.id ..
  exact ⟨_,words j i b,c.quiet b,c.move j i,c.other b f e⟩

theorem route (e : i ≠ j) (f : u ≠ v) : Route c.frame ρ S i j u v := by
  obtain ⟨k,a,b⟩ := c.room i u
  exact ((c.once words e.symm a.symm).flip.trans (c.once words a b)).trans
    (c.once words b.symm f.symm).flip

end Coordinates

end QIso.Corners
