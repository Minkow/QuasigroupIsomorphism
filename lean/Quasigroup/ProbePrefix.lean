import Quasigroup.ProbeRename

/-! An equivariant provisional value and the prefix test at every
length. Thresholds use cardinalities on the actual marked ground set. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset Prefix Probe
universe u v
variable {X : Type u} {Y : Type v} [DecidableEq X] [DecidableEq Y]
    {A : Finset X} {B : Finset Y} {s k b C : ℕ}

def Probe.neutral (A : Finset X) (b C : ℕ) : Provisional A b C := fun _ _ _ _ => False
abbrev Probe.tests (A : Finset X) (k b C s : ℕ) := system A k b C s (neutral A b C)

namespace Marked
variable {w : Marked A B} {F : Rows X} {G : Rows Y}
    (h : w.Related F G)

include h in
theorem check_eq (k s : ℕ) (a : Kind b C) (P L : List (↥A)) :
    (tests A k b C s).check F a P L ↔
      (tests B k b C s).check G a (P.map w.sub) (L.map w.sub) := by
  by_cases stable : ∃ D : Stable A s, D.F = F
  · obtain ⟨D,u⟩ := stable
    obtain ⟨E,v⟩ := h.stable D u
    subst F G
    rw [tests,tests,check_stable,check_stable]
    exact (ambient h).check_iff _ _ _ _
  have unstable : ¬∃ E : Stable B s, E.F = G := by
    rintro ⟨E,u⟩
    exact stable (h.back.stable E u)
  simp only [tests,system,dif_neg stable,dif_neg unstable,neutral]

omit [DecidableEq X] [DecidableEq Y] in
theorem filtered {U : Type*} {V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (e : U ≃ V) {f : U → Prop} {g : V → Prop} [DecidablePred f] [DecidablePred g]
    (ok : ∀ x, f x ↔ g (e x)) : (univ.filter f).image e = univ.filter g := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  simp [ok]

omit [DecidableEq X] [DecidableEq Y] in
theorem count_eq {U : Type*} {V : Type*} [Fintype U] [Fintype V] (e : U ≃ V)
    {f : U → Prop} {g : V → Prop} (ok : ∀ x, f x ↔ g (e x)) : tally f = tally g := by
  rw [tally,tally,← filtered e ok,card_image_of_injective _ e.injective]

omit [DecidableEq X] [DecidableEq Y] in
theorem live_eq {U : Type*} {V : Type*} [Fintype U] [Fintype V] (e : U ≃ V)
    {f : List U → Prop} {g : List V → Prop} (ok : ∀ L, f L ↔ g (L.map e)) (C u t : ℕ)
    (P : List U) : live C u f t P ↔ live C u g t (P.map e) := by
  induction t generalizing P with
  | zero => exact ok P
  | succ t ih =>
    have a : tally (fun x => live C u f t (x::P)) =
        tally (fun y => live C u g t (y::P.map e)) := count_eq e fun x => ih (x::P)
    rw [live,live,List.length_map,Fintype.card_congr e,a]

def index (w : Marked A B) (d : Catalogue.Index A (Kind b C)) : Catalogue.Index B (Kind b C) :=
  (d.1,d.2.1.map w.sub,d.2.2.map w.sub)

include h in
theorem field_eq (k s : ℕ) (d : Catalogue.Index A (Kind b C)) :
    ((tests A k b C s).field C F d).image w.sub = (tests B k b C s).field C G (w.index d) := by
  apply filtered w.sub
  intro x
  unfold index
  simp only [List.length_map]
  exact live_eq w.sub (check_eq h k s _ _) _ _ _ _

end Marked
end QIso.Geometry
