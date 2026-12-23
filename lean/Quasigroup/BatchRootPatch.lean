import Quasigroup.BatchRootSides

/-! Patch a determined row onto the given reference off that row. Injectivity uses disjoint images of the two pieces and needs no assumption on the outside values of the local map. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchRoot
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard Sweep
universe u v w t
variable {G : Type u} [Group G] {D α β : Type u} {P : Table α} {V : Family P}
  {n c k : ℕ} {ε : ℝ} {s : State G}
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000

variable (U : Family.Base V G) (i j : V.Names) (g : G) (f : α → α)

structure Patch : Prop where
  name : U.names.ρ g i = j
  old : ∀ x : Root V, f x.val = (U.old g x).val
  into : Set.MapsTo f (part V i) (part V j)
  distinct : Set.InjOn f (part V i)

namespace Patch
variable {U i j g f} (h : Patch U i j g f)

include h
theorem label {x : α} (e : x ∈ part V i) : V.label (f x) = U.names.ρ g (V.label x) := by
  by_cases v : V.label x = V.zero
  · rw [v, U.names.zero]
    let r : Root V := ⟨x,v⟩
    exact (congrArg V.label (h.old r)).trans (U.old g r).property
  have a := Finset.mem_singleton.mp (Or.resolve_left e (mt (V.at_zero x).mpr v))
  rw [a,h.name]
  rcases h.into e with root|u
  · let z : Root V := ⟨f x,(V.at_zero _).mpr root⟩
    let y := (U.old g).symm z
    have q : f y.val = f x :=
      (h.old y).trans (congrArg Subtype.val ((U.old g).apply_symm_apply z))
    have eq := h.distinct (V.old _ ((V.at_zero _).mp y.property)) e q
    exact (v ((congrArg V.label eq.symm).trans y.property)).elim
  exact Finset.mem_singleton.mp u

variable (w : Display U)
omit h in
def mix (w : Display U) (i : V.Names) (g : G) (f : α → α) (x : α) :=
  if x ∈ part V i then f x else w.send g x

theorem off {x : α} (o : x ∉ part V i) : w.send g x ∉ part V j := by
  have e := (w.valid g).maps i
  rw [h.name] at e
  intro m
  obtain ⟨y,p,t⟩ := e.symm ▸ (show w.send g x ∈ V.row {j} from m)
  exact o ((w.send g).injective t ▸ p)

theorem injective : Function.Injective (mix w i g f) := by
  intro x y e
  unfold mix at e
  split at e <;> split at e
  · exact h.distinct (by assumption) (by assumption) e
  · rename_i p q
    exact (h.off w q (e ▸ h.into p)).elim
  · rename_i p q
    exact (h.off w p (e.symm ▸ h.into q)).elim
  exact (w.send g).injective e
end Patch
end QIso.BatchRoot

