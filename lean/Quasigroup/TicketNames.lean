import Quasigroup.TicketChoice

/-! Read one set of old orbit names for the whole extension, or one for a final block pointed to by a single element of the extension. -/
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

def names (L : Layout G A s k h vy) : Finset Ω :=
  univ.filter fun i => ∃ x : ↥L.extension, G.index x.val = i

def portion (L : Layout G A s k h vy) (v : G.Valid) (x : ↥L.extension) : Finset Ω :=
  univ.filter fun i => ∃ y : ↥L.extension, (L.family v).E x y ∧ G.index y.val = i

theorem in_names (a : Ω) : a ∈ L.names ↔ ∃ x : ↥L.extension, G.index x.val = a :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem in_portion (v : G.Valid) (x : ↥L.extension) (a : Ω) :
    a ∈ L.portion v x ↔ ∃ y : ↥L.extension, (L.family v).E x y ∧ G.index y.val = a :=
  mem_filter.trans (and_iff_right (mem_univ _))

variable {e : α ≃ β} {j : Ω ≃ Γ}

theorem Readout.names (t : L.Readout Z e) (w : ∀ a, j (G.index a) = J.index (e a)) :
    L.names.image j = Z.names := by
  obtain ⟨q,g,r,_,_⟩ := t
  ext i
  obtain ⟨a,rfl⟩ := j.surjective i
  rw [show j a ∈ L.names.image j ↔ a ∈ L.names by simp,in_names,in_names]
  apply Equiv.exists_congr q
  intro x
  rw [r,← w,j.injective.eq_iff]

theorem Readout.portion (t : L.Readout Z e) (w : ∀ a, j (G.index a) = J.index (e a))
    (v : G.Valid) (u : J.Valid) (x : ↥L.extension) :
    ∃ y : ↥Z.extension, y.val = e x.val ∧ (L.portion v x).image j = Z.portion u y := by
  obtain ⟨q,g,r,h,_⟩ := t
  refine ⟨q x,r x,?_⟩
  ext i
  obtain ⟨a,rfl⟩ := j.surjective i
  rw [show j a ∈ (L.portion v x).image j ↔ a ∈ L.portion v x by simp,in_portion,in_portion]
  apply Equiv.exists_congr q
  intro b
  rw [r,← w,j.injective.eq_iff,(h.transported v u).labels]

end Layout

end QIso.Geometry

