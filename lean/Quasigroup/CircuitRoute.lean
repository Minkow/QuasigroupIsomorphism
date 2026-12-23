import Quasigroup.CircuitGraph

/-! Paths, distances and a single circuit joining two distinct
ends in the same restricted component. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank
open Finset
universe u
variable {X : Type u} [DecidableEq X] {R : Rank X} {x y z a : X} {k m n j : ℕ}

inductive Route (R : Rank X) (k : ℕ) (x : X) : X → ℕ → Prop where
  | nil : R.Route k x x 0
  | step {y z : X} {n : ℕ} (prev : R.Route k x y n) (edge : R.Edge k y z) :
      R.Route k x z (n+1)

theorem Edge.route (e : R.Edge k x y) : R.Route k x y 1 := .step .nil e

theorem Route.append (p : R.Route k x y m) (q : R.Route k y z n) :
    R.Route k x z (m+n) := by
  induction q with
  | nil => exact p
  | step _ e ih => exact .step ih e

theorem Route.reverse (p : R.Route k x y m) : R.Route k y x m := by
  induction p with
  | nil => exact .nil
  | step _ e ih => rw [add_comm]; exact e.symm.route.append ih

theorem Route.split (p : R.Route k x y m) (le : j ≤ m) :
    ∃ z, R.Route k x z j ∧ R.Route k z y (m-j) := by
  induction p with
  | nil =>
    have e : j = 0 := by omega
    rw [e]
    exact ⟨_,.nil,.nil⟩
  | @step y z n q e ih =>
    by_cases w : j = n+1
    · rw [w,Nat.sub_self]
      exact ⟨z,.step q e,.nil⟩
    obtain ⟨a,l,r⟩ := ih (by omega)
    rw [show n+1-j = n-j+1 by omega]
    exact ⟨a,l,.step r e⟩

theorem Route.spread (p : R.Route k x y m) (start : ∃ a, R.Neighbor k x a) :
    ∃ b, R.Neighbor k y b := by
  induction p with
  | nil => exact start
  | step _ e ih =>
    obtain ⟨_,ok⟩ := ih
    exact e.inherit_neighbor ok

def Connected (R : Rank X) (k : ℕ) (x y : X) := ∃ m, R.Route k x y m

theorem Connected.refl (R : Rank X) (k : ℕ) (x : X) : R.Connected k x x :=
  ⟨0,.nil⟩

theorem Connected.symm (p : R.Connected k x y) : R.Connected k y x :=
  p.elim fun n q => ⟨n,q.reverse⟩

theorem Connected.trans (p : R.Connected k x y) (q : R.Connected k y z) : R.Connected k x z := by
  obtain ⟨m,f⟩ := p
  obtain ⟨n,g⟩ := q
  exact ⟨_,f.append g⟩

theorem Connected.shortest (p : R.Connected k x y) :
    ∃ m, R.Route k x y m ∧ ∀ n, R.Route k x y n → m ≤ n :=
  ⟨Nat.find p,Nat.find_spec p,fun _ h => Nat.find_min' p h⟩

variable [Fintype X]

def part (R : Rank X) (k : ℕ) (x : X) := univ.filter (R.Connected k x)

theorem mem_part : y ∈ R.part k x ↔ R.Connected k x y := by simp [part]

theorem Connected.part_eq (p : R.Connected k x y) : R.part k x = R.part k y := by
  ext a
  simp only [mem_part]
  exact ⟨p.symm.trans,p.trans⟩

theorem Circuit.in_part {C : Finset X} (c : R.Circuit C) (hx : x ∈ C)
    (size : C.card ≤ k) (p : R.Connected k a x) : C ⊆ R.part k a := by
  intro y hy
  rw [mem_part]
  by_cases e : x = y
  · rwa [← e]
  exact p.trans ⟨1,(show R.Edge k x y from ⟨e,C,c,hx,hy,size⟩).route⟩

theorem Route.circuit (p : R.Route k x y m) (start : R.Connected k a x) (ne : x ≠ y) :
    ∃ C ⊆ R.part k a, R.Circuit C ∧ x ∈ C ∧ y ∈ C ∧ C.card ≤ m*k := by
  induction p with
  | nil => exact (ne rfl).elim
  | @step u v n q e ih =>
    obtain ⟨_,D,cd,ud,vd,len⟩ := e
    have sub := cd.in_part ud len (start.trans ⟨n,q⟩)
    by_cases h : x = u
    · exact ⟨D,sub,cd,h.symm ▸ ud,vd,len.trans (Nat.le_mul_of_pos_left _ (by omega))⟩
    obtain ⟨C,cs,cc,xc,uc,sz⟩ := ih h
    obtain ⟨T,ts,ct,xt,vt⟩ := cc.join cd xc uc ud vd
    rw [add_mul,one_mul]
    exact ⟨T,ts.trans (union_subset cs sub),ct,xt,vt,
      (card_le_card ts).trans ((card_union_le _ _).trans (Nat.add_le_add sz len))⟩

end QIso.Geometry.Rank
