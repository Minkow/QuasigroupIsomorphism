import Quasigroup.WindowRunData

/-! Use an arbitrary short representative returned by the list lookup. Translation by a short combination is independent of that choice. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace QIso.WindowRun
open Finset
universe u v
variable {Ω : Type v} {G : Type u} {p r : ℕ}
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 17200
set_option synthInstance.maxHeartbeats 295000
open Entropy Entropy.Window
variable [Fintype Ω] [Nonempty Ω] [AddCommGroup G] [DecidableEq G] [NeZero p]
  {W : Window G} {X : Ω → G} {T : Input Ω G p r}
  {hP : ∀ x : G, p • x = 0}
  {C D E : Finset G}

namespace Models
variable (m : Models T W X hP)
include m

variable {V : Type u} [AddCommGroup V]
    (hx : W.Fits X 1) (room : 4*r ≤ W.radius) (S : W.Space V r)
include hx room

omit [Nonempty Ω] in
theorem adjusted (i : V) (v : Request Ω r) (c : Scalars p r) :
    T.translate (T.lift (W.view (S.rep i))) v c = W.view (S.raw hP X v (i,c)) := by
  have e := m.lookup (show W.view (S.rep i) ∈ W.shortValues r from ⟨_,S.short i,rfl⟩)
  have b := combination_short hP hx v c
  rw [m.shifts]
  exact W.merge (e.1.trans (by omega)) ((S.short i).trans (by omega))
    (b.trans (by omega)) (b.trans (by omega)) e.2 rfl

omit [Nonempty Ω] in
theorem expansion (h : (↑C : Set G) = S.code) (v : Request Ω r) :
    (↑(T.generated C v) : Set G) = S.expand hP X v := by
  ext y
  rw [mem_coe,Input.generated,mem_image]
  constructor
  · rintro ⟨⟨a,c⟩,h',rfl⟩
    have e : a ∈ S.code := h ▸ (show a ∈ (↑C : Set G) from (mem_product.mp h').1)
    obtain ⟨i,rfl⟩ := (S.code_iff _).mp e
    exact ⟨(i,c),(m.adjusted hx room S i v c).symm⟩
  rintro ⟨⟨i,c⟩,rfl⟩
  have ha : W.view (S.rep i) ∈ C := by
    rw [← mem_coe,h]
    exact (S.code_iff _).mpr ⟨i,rfl⟩
  exact ⟨(_,c),mem_product.mpr ⟨ha,mem_univ _⟩,m.adjusted hx room S i v c⟩

end Models

end QIso.WindowRun

