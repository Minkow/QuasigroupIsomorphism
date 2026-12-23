import Quasigroup.NameRoundsMovers

/-! Recover the slope group of a root gate directly from a generating list acting through the root coset. The map to the root need not be injective. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameSeed
open Equiv Short Schreier Glue Geometry Outline NameLift NameRounds Carry Clifford
universe u v w t
variable {α β δ : Type u} [Fintype α] [Fintype β] [Fintype δ]
    {P : Table α} {Q : Table β} {M N : Table δ} {H H' : Stage M} {K K' : Stage N}
    {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 5100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 345000

variable {I J G : Type u} [Group G] {D : Gate I J}

structure Source (G : Type u) [Group G] (D : Gate I J) where
  r : Range G
  F : r.Way I J
  exact : ∀ e, e ∈ D.accepts ↔ ∃ x, ∃ p : r.has x, F.map x p = e

namespace Source
variable (u : Source G D)

theorem root : u.F.root ∈ D.accepts :=
  (u.exact _).mpr ⟨u.r.r,u.r.first,rfl⟩

def decode : groupOf u.r.S →* D.slope u.root :=
  letI := u.F.action
  (MulAction.toPermHom (groupOf u.r.S) I).codRestrict _ (by
    intro g
    have e := (u.exact _).mpr ⟨u.r.atKey g,u.r.ok g,rfl⟩
    have p : MulAction.toPermHom (groupOf u.r.S) I g =
        (u.F.map _ (u.r.ok g)).trans u.F.root.symm := Equiv.ext fun _ => rfl
    rw [p]
    exact D.quotient u.root e)

theorem decode_apply (g : groupOf u.r.S) (x : I) :
    u.F.root ((u.decode g).val x) = u.F.map _ (u.r.ok g) x := u.F.apply g x

theorem onto : Function.Surjective u.decode := by
  intro x
  obtain ⟨g,p,q⟩ := (u.exact (x.val.trans u.F.root)).mp x.property
  obtain ⟨h,rfl⟩ := u.r.cover g p
  refine ⟨h,Subtype.ext (Equiv.ext fun i => u.F.root.injective ?_)⟩
  rw [u.decode_apply,q]
  rfl

def keys := (Short.internal u.r.S).map u.decode

theorem generated : groupOf u.keys = ⊤ := by
  rw [keys,Sims.project,Short.internal_all]
  exact Subgroup.map_top_of_surjective _ u.onto

theorem length : u.keys.length = u.r.S.length := by
  simp [keys,Short.internal]
end Source

end QIso.NameSeed

