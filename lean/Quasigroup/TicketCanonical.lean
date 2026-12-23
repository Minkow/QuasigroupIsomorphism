import Quasigroup.TicketRead

/-! A ticket determines the extension as a subset of the original table. The same point map works with any independently selected optimizer representation. -/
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

theorem equal_base {S T : Finset α} (a : P.Closed ↑S) (b : P.Closed ↑T) (e : S = T) :
    ∃ d : ↥S ≃ ↥T, (P.restrict a).Iso (P.restrict b) d ∧ ∀ x, (d x).val = x.val := by
  subst T
  exact ⟨Equiv.refl _,fun _ _ => rfl,fun _ => rfl⟩

attribute [local irreducible] extension in

theorem read_unchanged (h : L.extension = U.extension)
    (g : L.selected.V ≃+ U.selected.V)
    (a : L.selected.labels.Preserves U.selected.labels g.toEquiv)
    (tokens : ∀ (x : ↥L.extension) (y : ↥U.extension), x.val = y.val →
      ∀ w, w ∈ L.positions x ↔ g w ∈ U.positions y) :
    L.Readout U (Equiv.refl α) := by
  obtain ⟨d,i,v⟩ := equal_base L.K1.1 U.K1.1 h
  refine ⟨d,g,v,⟨i,?_,fun x => tokens x (d x) (v x).symm⟩,a⟩
  intro x
  rw [v]

theorem canonical (same : L.U.other = U.U.other) (stamp : L.fixed = U.fixed)
    (ticket : L.ticket = U.ticket) :
    L.extension = U.extension ∧ L.Readout U (Equiv.refl α) := by
  have X := completion_eq same stamp ticket
  obtain ⟨a,b⟩ := seed_eq X ticket
  have prime := (Prod.mk.inj stamp).1
  cases L with
  | mk W S fx hx p hp dvdX up gap E =>
  cases U with
  | mk Y T fy hy q hq dvdY uq gap' R =>
  change W = Y at X
  subst Y
  change HEq S T at a
  have se := eq_of_heq a
  subst T
  change p = q at prime
  subst q
  have origin : E.origin = R.origin := eq_of_heq b
  obtain ⟨selected,g,m,at_name⟩ := Ticket.fixed E R origin
  have t : W.H.generated (W.D.inject k W.start) E.selected =
      W.H.generated (W.D.inject k W.start) R.selected := by rw [selected]
  refine ⟨t,read_unchanged t g m ?_⟩
  intro x y xy w
  simp only [positions,picked,embedding]
  change (∃ i ∈ E.selected, G.index x.val = (W.D.inject k W.start i).val ∧
    E.labels.atName (W.F.label i) w) ↔
    ∃ i ∈ R.selected, G.index y.val = (W.D.inject k W.start i).val ∧
    R.labels.atName (W.F.label i) (g w)
  simp only [selected,xy,at_name]
end Layout

end QIso.Geometry

