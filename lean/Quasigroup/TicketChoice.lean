import Quasigroup.TicketCanonical

/-! Choose one target realization for each valid raw record. This choice depends only on the target data, the fixed numerical parameters and the record. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset Rank Probe FSize Parameters
universe u v w t
variable {α : Type u} {β : Type w} [Fintype α] [Fintype β]
  {P : Table α} {Q : Table β} {Ω Γ : Type v} [DecidableEq Ω] [DecidableEq Γ] [Fintype Ω] [Fintype Γ]
  {A : Finset Ω} {B : Finset Γ} {s k h C M : ℕ}
  {G : OrbitData P Ω C M} {J : OrbitData Q Γ C M} {vy : VeblenYoung.{v}}

namespace Layout
variable {L U : Layout G A s k h vy} {Z : Layout J B s k h vy}

attribute [local irreducible] extension in
theorem Readout.replace {V : Layout J B s k h vy} {e : α ≃ β}
    (p : L.Readout Z e) (q : Z.Readout V (Equiv.refl β)) : L.Readout V e := by
  obtain ⟨d,g,t,c,h⟩ := p
  obtain ⟨b,w,u,y,r⟩ := q
  exact ⟨d.trans b,g.trans w,fun x => (u (d x)).trans (t x),
    ⟨fun x z => (congrArg b (c.iso x z)).trans (y.iso (d x) (d z)),
      fun x => (c.base x).trans (y.base (d x)),
      fun x a => (c.tokens x a).trans (y.tokens (d x) (g a))⟩,
    ⟨fun a => (h.unary a).trans (r.unary (g a)),
      fun a b => (h.binary a b).trans (r.binary (g a) (g b))⟩⟩

def Fits (L : Layout G A s k h vy) (t : Parameters.Ticket (↥B)) (Z : Layout J B s k h vy) :=
  Z.U.other = neutral B (FSize.b h C) C ∧ Z.fixed = L.fixed ∧ Z.ticket = t

def read (L : Layout G A s k h vy) (J : OrbitData Q Γ C M)
    (t : Parameters.Ticket (↥B)) : Option (Layout J B s k h vy) :=
  if v : ∃ Z : Layout J B s k h vy, L.Fits t Z then some v.choose else none

theorem recover {t : Parameters.Ticket (↥B)} (p : L.Fits t Z) :
    ∃ V, L.read J t = some V ∧ L.Fits t V ∧ Z.extension = V.extension ∧
      Z.Readout V (Equiv.refl β) := by
  have v : ∃ V : Layout J B s k h vy, L.Fits t V := ⟨Z,p⟩
  have u := v.choose_spec
  exact ⟨v.choose,dif_pos v,u,canonical (p.1.trans u.1.symm) (p.2.1.trans u.2.1.symm)
    (p.2.2.trans u.2.2.symm)⟩

theorem matches_choice {f : Correspondence G J A B} (m : f.Matches L Z) :
    ∃ V, L.read J Z.ticket = some V ∧ L.Readout V f.e := by
  have fit : L.Fits Z.ticket Z :=
    ⟨m.1,Prod.ext m.2.2.1 (Prod.ext m.2.2.2.1 (Prod.ext m.2.2.2.2.1 m.2.2.2.2.2.1)),rfl⟩
  obtain ⟨V,e,_,_,g⟩ := recover fit
  exact ⟨V,e,Readout.replace m.align g⟩

end Layout

end QIso.Geometry

