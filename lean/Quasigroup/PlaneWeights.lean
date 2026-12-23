import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Algebra.BigOperators.Pi

/-! Extract a simultaneous weight in any nonzero stable subgroup.
Apply one linear factor at a time, stopping before the vector vanishes. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Planes
universe u v w z
variable {I : Type u} {K : Type v}

local notation "End" => AddMonoid.End
variable {D : Type w} {M : Type z} [AddCommGroup M]
    {a : D → End M} {r : K → End M} {v : M}

def peel (a : End M) (r : K → End M) : List K → M → M
  | [],x => x
  | k::l,x => peel a r l ((a-r k) x)

def At (a : D → End M) (r : K → End M) (c : D → K) (x : M) :=
  ∀ i, a i x = r (c i) x

structure Spectrum (a : D → End M) (r : K → End M) : Prop where
  axes : ∀ i j, Commute (a i) (a j)
  scalars : ∀ k l, Commute (r k) (r l)
  mixed : ∀ i k, Commute (a i) (r k)
  apart : ∀ k l, k ≠ l → Function.Injective ⇑(r k-r l)
  split : ∀ i, ∃ l, ∀ x, peel (a i) r l x = 0

theorem eigen (a : End M) (r : K → End M) {l : List K} (kill : peel a r l v = 0)
    {P : M → Prop} (stable : ∀ k x, P x → P ((a-r k) x)) (m : P v) (nz : v ≠ 0) :
    ∃ w, P w ∧ w ≠ 0 ∧ ∃ k, a w = r k w := by
  induction l generalizing v with
  | nil => exact False.elim (nz kill)
  | cons k l ih =>
    by_cases h : (a-r k) v = 0
    · exact ⟨_,m,nz,k,sub_eq_zero.mp h⟩
    exact ih kill (stable _ _ m) h

theorem push {b c f : End M} (p : Commute b f) (q : Commute c f) (eq : b v = c v) :
    b (f v) = c (f v) := by
  change (b*f) v = (c*f) v
  rw [p.eq,q.eq]
  exact congrArg f eq

namespace Spectrum
variable (h : Spectrum a r)
include h

theorem diff {i j : D} {k t : K} (e : a i v = r k v) :
    a i ((a j-r t) v) = r k ((a j-r t) v) :=
  push ((h.axes i j).sub_right (h.mixed _ _))
    ((h.mixed j k).symm.sub_right (h.scalars _ _)) e

theorem select {P : M → Prop} (stable : ∀ i k x, P x → P ((a i-r k) x))
    (m : P v) (nz : v ≠ 0) (S : Finset D) :
    ∃ w, P w ∧ w ≠ 0 ∧ ∀ j ∈ S, ∃ k, a j w = r k w := by
  induction S using Finset.induction_on with
  | empty => exact ⟨v,m,nz,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨y,my,ne,t⟩ := ih
    obtain ⟨l,kill⟩ := h.split i
    let Q := fun x => P x ∧ ∀ j ∈ S, ∃ k, a j x = r k x
    have st (k x) (u : Q x) : Q ((a i-r k) x) := by
      refine ⟨stable _ _ _ u.1,fun j b => ?_⟩
      obtain ⟨c,e⟩ := u.2 j b
      exact ⟨c,h.diff e⟩
    obtain ⟨w,mw,z,d⟩ := eigen _ _ (kill y) st ⟨my,t⟩ ne
    exact ⟨w,mw.1,z,fun j b => (Finset.mem_insert.mp b).elim (fun e => e.symm ▸ d) (mw.2 j)⟩

theorem witness [Fintype D] {P : M → Prop} (stable : ∀ i k x, P x → P ((a i-r k) x))
    (m : P v) (nz : v ≠ 0) :
    ∃ w, P w ∧ w ≠ 0 ∧ ∃ c, At a r c w := by
  obtain ⟨w,p,e,t⟩ := h.select stable m nz Finset.univ
  choose c q using fun i => t i (Finset.mem_univ i)
  exact ⟨w,p,e,c,q⟩

end Spectrum

end QIso.Planes
