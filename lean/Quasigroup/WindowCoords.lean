import Quasigroup.WindowSpace
import Quasigroup.WindowQuotient
import Quasigroup.FibreContract

/-! Construct the entropy chart from genuine short representatives,
choosing an origin separately in every occupied coset. -/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy.Window.Space
open Law
variable {Ω G V : Type*} [AddCommGroup G] [AddCommGroup V] {W : Window G}
  {r s : ℕ} (S : W.Space V r)

def pos (x y : G) : V := Classical.epsilon fun i => S.Match x y i

theorem pos_eq {x y : G} {i : V} (hy : W.size y ≤ W.radius) (hr : r ≤ W.radius)
    (h : S.Match x y i) : S.pos x y = i :=
  S.unique_match hy hr (Classical.epsilon_spec (show ∃ j, S.Match x y j from ⟨i,h⟩)) h

theorem matched {x y : G} (hx : W.size x ≤ W.radius) (hr : r ≤ W.radius)
    (h : S.label x = S.label y) : S.Match x y (S.pos x y) :=
  Classical.epsilon_spec (S.witness hx hr h)

def origin (X : Ω → G) (x : Ω) : G :=
  Classical.epsilon fun y => y ∈ Set.range X ∧ S.label y = S.label (X x)

def coord (X : Ω → G) (x : Ω) : V := S.pos (X x) (S.origin X x)

theorem origin_spec (X : Ω → G) (x : Ω) :
    S.origin X x ∈ Set.range X ∧ S.label (S.origin X x) = S.label (X x) :=
  Classical.epsilon_spec (show ∃ y, y ∈ Set.range X ∧ S.label y = S.label (X x) from
    ⟨X x,Set.mem_range_self _,rfl⟩)

theorem origin_eq {X : Ω → G} {x y : Ω} (h : S.label (X x) = S.label (X y)) :
    S.origin X x = S.origin X y := by
  unfold origin
  rw [h]

theorem origin_size {X : Ω → G} (hx : W.Fits X s) (x : Ω) :
    W.size (S.origin X x) ≤ s := by
  obtain ⟨y,e⟩ := (S.origin_spec X x).1
  rw [← e]
  exact hx y

theorem coord_match {X : Ω → G} (hx : W.Fits X s) (hs : s ≤ W.radius)
    (hr : r ≤ W.radius) (x : Ω) : S.Match (X x) (S.origin X x) (S.coord X x) :=
  S.matched ((hx x).trans hs) hr (S.origin_spec X x).2.symm

theorem coord_sub {X : Ω → G} (hx : W.Fits X s) (cap : s+r ≤ W.radius)
    (hr : 2*r ≤ W.radius) (x y : Ω) (h : S.label (X x) = S.label (X y)) :
    S.Match (X x) (X y) (S.coord X x-S.coord X y) := by
  have ha := S.coord_match hx (by omega) (by omega) x
  have hb := S.coord_match hx (by omega) (by omega) y
  rw [S.origin_eq h] at ha
  have hy := hx y
  have ht := S.origin_size hx y
  rw [sub_eq_add_neg]
  exact S.match_trans (by omega) (by omega) hr ha
    (S.match_reverse (by omega) (by omega) hr hb)

theorem same_point {X : Ω → G} (hx : W.Fits X s) (cap : s+r ≤ W.radius)
    (hr : 2*r ≤ W.radius) (x y : Ω) :
    W.view (X x) = W.view (X y) ↔
      S.coord X x = S.coord X y ∧ S.label (X x) = S.label (X y) := by
  have a := hx x
  have b := hx y
  constructor
  · intro h
    have e := S.read_eq (by omega) (by omega) hr h
    exact ⟨sub_eq_zero.mp (S.unique_match (by omega) (by omega)
      (S.coord_sub hx cap hr x y e) (S.match_of_eq (by omega) (by omega) h)),e⟩
  · rintro ⟨h,e⟩
    have f := S.coord_sub hx cap hr x y e
    rw [h,sub_self] at f
    exact Eq.trans f (Eq.symm (S.match_of_eq (x := X y) (y := X y)
      (by omega) (by omega) rfl))

theorem pair_short {X : Ω → G} (hx : W.Fits X s) : W.Fits (Law.plus X X) (s+s) :=
  fun w => (W.add _ _).trans (Nat.add_le_add (hx w.1) (hx w.2))

theorem add_pair {X : Ω → G} (hx : W.Fits X s) (cap : 2*s+r ≤ W.radius)
    (hr : 2*r ≤ W.radius) (a b : Ω × Ω)
    (u : S.label (X a.1) = S.label (X b.1)) (v : S.label (X a.2) = S.label (X b.2)) :
    S.Match (Law.plus X X a) (Law.plus X X b)
      (Law.plus (S.coord X) (S.coord X) a - Law.plus (S.coord X) (S.coord X) b) := by
  have h₁ := S.coord_sub hx (by omega) hr _ _ u
  have h₂ := S.coord_sub hx (by omega) hr _ _ v
  have ha := hx a.1
  have hb := hx b.1
  have hc := hx a.2
  have hd := hx b.2
  rw [Law.plus,Law.plus,Law.plus,Law.plus,add_sub_add_comm]
  exact S.match_add (by omega) (by omega) (by omega) (by omega) (by omega) hr h₁ h₂

theorem same_pair {X : Ω → G} (hx : W.Fits X s) (cap : 2*s+r ≤ W.radius)
    (hr : 2*r ≤ W.radius) (a b : Ω × Ω)
    (u : S.label (X a.1) = S.label (X b.1)) (v : S.label (X a.2) = S.label (X b.2)) :
    S.label (Law.plus X X a) = S.label (Law.plus X X b) := by
  have ha := pair_short hx a
  have hb := pair_short hx b
  exact S.same (by omega) (by omega) hr (S.add_pair hx cap hr a b u v)

def chart {X : Ω → G} (hx : W.Fits X s) (cap : 2*s+r ≤ W.radius)
    (hr : 2*r ≤ W.radius) : FibreChart Ω V G G where
  label := S.label ∘ X
  value := S.coord X
  target := S.label ∘ (Law.plus X X)
  total := S.coord (Law.plus X X)
  labels := S.same_pair hx cap hr
  shift := by
    intro a b h k
    have hb := pair_short hx b
    have e := S.same_pair hx cap hr a b h k
    exact S.unique_match (by omega) (by omega) (S.coord_sub (pair_short hx) (by omega) hr a b e)
      (S.add_pair hx cap hr a b h k)

end QIso.Entropy.Window.Space
