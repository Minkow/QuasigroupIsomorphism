import Quasigroup.WindowSpace

/-! A quotient observation for the next use of local masking.
The radius is charged once against the original observation. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Entropy.Window.Space
variable {G V : Type*} [AddCommGroup G] [AddCommGroup V] {W : Window G}
  {r : ℕ} (S : W.Space V r)

theorem match_diff {x y : G} {i : V}
    (hy : W.size y ≤ W.radius) (hd : W.size x + W.size y ≤ W.radius)
    (hr : r ≤ W.radius) :
    S.Match x y i ↔ W.view (x-y) = W.view (S.rep i) := by
  have e := W.translate (x-y) (S.rep i) y ((W.sub x y).trans hd) ((S.short _).trans hr) hy
  rw [sub_add_cancel,add_comm (S.rep i)] at e
  exact e

theorem same_iff {x y : G}
    (hx : W.size x ≤ W.radius) (hy : W.size y+r ≤ W.radius) (hr : 2*r ≤ W.radius) :
    S.label x = S.label y ↔ ∃ i, S.Match x y i :=
  ⟨S.witness hx (by omega),fun ⟨_,h⟩ => S.same hx hy hr h⟩

theorem read_eq {x y : G} (hx : W.size x ≤ W.radius) (hy : W.size y+r ≤ W.radius)
    (hr : 2*r ≤ W.radius) (h : W.view x = W.view y) :
    S.label x = S.label y :=
  S.same hx hy hr (S.match_of_eq (by omega) (by omega) h)

theorem translate {b : ℕ} (cap : 2*b+r ≤ W.radius) (hr : 2*r ≤ W.radius)
    (x y a : G) (hx : W.size x ≤ b) (hy : W.size y ≤ b) (ha : W.size a ≤ b) :
    S.label (x+a) = S.label (y+a) ↔ S.label x = S.label y := by
  have hu := W.add x a
  have hv := W.add y a
  rw [S.same_iff (by omega) (by omega) hr,S.same_iff (by omega) (by omega) hr]
  apply exists_congr
  intro i
  have hia := S.short i
  unfold Match
  rw [add_right_comm y a (S.rep i),W.translate _ _ _ (by omega)
    ((W.add _ _).trans (by omega)) (by omega)]

theorem scale {b : ℕ} (cap : 2*b+r ≤ W.radius) (hr : 2*r ≤ W.radius)
    (n : ℕ) (x y : G) (hx : W.size x ≤ b) (hy : W.size y ≤ b)
    (e : S.label x = S.label y) :
    S.label (n • x) = S.label (n • y) := by
  obtain ⟨i,hi⟩ := S.witness (by omega) (by omega) e
  have hx' := W.scale n x
  have hy' := W.scale n y
  exact S.same (by omega) (by omega) hr (S.match_scale (by omega) (by omega) hr n hi)

def reduce {b : ℕ} (cap : 2*b+r ≤ W.radius) (hr : 2*r ≤ W.radius) : Window G where
  radius := b
  size := W.size
  view := S.label
  zero := W.zero
  add := W.add
  neg := W.neg
  scale := W.scale
  translate := S.translate cap hr
  linear := S.scale cap hr

end QIso.Entropy.Window.Space
