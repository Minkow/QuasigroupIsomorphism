import Quasigroup.WindowMasking

/-!
# Actual subspaces of locally observed formal sums

The finite abelian group V indexes true values. Only the representative
map lands in the formal coefficient group G. Representatives need not
be a homomorphism into G, even after shortening.
-/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy.Window
variable {G V : Type*} [AddCommGroup G] [AddCommGroup V] {W : Window G}
  {r : ℕ}

structure Space (W : Window G) (V : Type*) [AddCommGroup V] (r : ℕ) where
  rep : V → G
  short : ∀ x, W.size (rep x) ≤ r
  zero : W.view (rep 0) = W.view 0
  plus : ∀ x y, W.view (rep (x+y)) = W.view (rep x + rep y)
  unique : Function.Injective (W.view ∘ rep)

namespace Space
variable (S : W.Space V r)

def Match (x y : G) (i : V) := W.view x = W.view (y + S.rep i)

def orbit (x : G) := Set.range (fun i => W.view (x + S.rep i))

def label (x : G) := Function.invFun S.orbit (S.orbit x)

theorem label_eq (x y : G) : S.label x = S.label y ↔ S.orbit x = S.orbit y := by
  constructor
  · intro h
    have e := congrArg S.orbit h
    simpa only [label,Function.invFun_eq (Set.mem_range_self _)] using e
  · exact fun e => congrArg (Function.invFun S.orbit) e

theorem in_orbit (x : G) (hx : W.size x ≤ W.radius) (hr : r ≤ W.radius) :
    W.view x ∈ S.orbit x := by
  refine ⟨0,?_⟩
  have h := W.merge hx hx ((S.short _).trans hr) (W.zero.le.trans (Nat.zero_le _)) rfl S.zero
  simpa only [add_zero] using h

theorem witness {x y : G} (hx : W.size x ≤ W.radius) (hr : r ≤ W.radius)
    (h : S.label x = S.label y) : ∃ i, S.Match x y i := by
  have e := S.in_orbit x hx hr
  rw [(S.label_eq x y).mp h] at e
  obtain ⟨i,hi⟩ := e
  exact ⟨i,hi.symm⟩

theorem unique_match {x y : G} {i j : V} (hy : W.size y ≤ W.radius) (hr : r ≤ W.radius)
    (a : S.Match x y i) (b : S.Match x y j) : i = j := by
  have e := Eq.trans (Eq.symm a) b
  rw [add_comm y,add_comm y] at e
  exact S.unique ((W.translate _ _ _ ((S.short i).trans hr) ((S.short j).trans hr) hy).mp e)

theorem same {x y : G} {i : V} (hx : W.size x ≤ W.radius)
    (hy : W.size y+r ≤ W.radius) (hr : 2*r ≤ W.radius) (h : S.Match x y i) :
    S.label x = S.label y := by
  have e (j : V) :
      W.view (x+S.rep j) = W.view (y+S.rep (i+j)) := by
    have hi : W.size (y+S.rep i) ≤ W.radius :=
      (W.add _ _).trans ((Nat.add_le_add_left (S.short _) _).trans hy)
    have hj := (S.short j).trans (show r ≤ W.radius by omega)
    have hb : W.size (S.rep i + S.rep j) ≤ W.radius :=
      (W.add _ _).trans ((Nat.add_le_add (S.short _) (S.short _)).trans (by omega))
    rw [(W.translate _ _ _ hx hi hj).mpr h,add_assoc]
    exact W.merge (by omega) (by omega) hb ((S.short _).trans (by omega)) rfl (S.plus _ _).symm
  rw [label_eq]
  ext a
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨_,(e j).symm⟩
  · rintro ⟨j,rfl⟩
    exact ⟨-i+j,by simpa only [add_neg_cancel_left] using e (-i+j)⟩

theorem match_of_eq {x y : G} (hy : W.size y ≤ W.radius) (hr : r ≤ W.radius)
    (e : W.view x = W.view y) : S.Match x y 0 := by
  have h := W.merge hy hy ((S.short _).trans hr) (W.zero.le.trans (Nat.zero_le _)) rfl S.zero
  rw [add_zero] at h
  exact e.trans h.symm

theorem match_add {x y a b : G} {i j : V}
    (hx : W.size x ≤ W.radius) (hy : W.size y+r ≤ W.radius)
    (ha : W.size a ≤ W.radius) (hb : W.size b+r ≤ W.radius)
    (hs : W.size y + W.size b ≤ W.radius) (hr : 2*r ≤ W.radius)
    (h : S.Match x y i) (k : S.Match a b j) : S.Match (x+a) (y+b) (i+j) := by
  have hi : W.size (y+S.rep i) ≤ W.radius :=
    (W.add _ _).trans ((Nat.add_le_add_left (S.short _) _).trans hy)
  have hj : W.size (b+S.rep j) ≤ W.radius :=
    (W.add _ _).trans ((Nat.add_le_add_left (S.short _) _).trans hb)
  have he := W.merge hx hi ha hj h k
  rw [add_add_add_comm y] at he
  have hd := (W.add y b).trans hs
  exact he.trans (W.merge hd hd ((W.add _ _).trans
    ((Nat.add_le_add (S.short i) (S.short j)).trans (by omega)))
    ((S.short _).trans (by omega)) rfl (S.plus _ _).symm)

theorem match_reverse {x y : G} {i : V} (hx : W.size x+r ≤ W.radius)
    (hy : W.size y+r ≤ W.radius) (hr : 2*r ≤ W.radius)
    (h : S.Match x y i) : S.Match y x (-i) := by
  have e := (W.translate x (y+S.rep i) (S.rep (-i)) (by omega)
    ((W.add _ _).trans ((Nat.add_le_add_left (S.short _) _).trans hy))
    ((S.short _).trans (by omega))).mpr h
  have k : W.view (S.rep i + S.rep (-i)) = W.view 0 := by
    rw [← S.plus,add_neg_cancel,S.zero]
  rw [add_assoc,W.merge (x := y) (y := y) (by omega) (by omega)
    ((W.add _ _).trans ((Nat.add_le_add (S.short _) (S.short _)).trans (by omega)))
    (W.zero.le.trans (Nat.zero_le _)) rfl k,add_zero] at e
  exact e.symm

theorem match_trans {x y z : G} {i j : V} (hy : W.size y ≤ W.radius)
    (hz : W.size z+r ≤ W.radius) (hr : 2*r ≤ W.radius)
    (h : S.Match x y i) (k : S.Match y z j) : S.Match x z (i+j) := by
  have e := (W.translate y (z+S.rep j) (S.rep i) hy
    ((W.add _ _).trans ((Nat.add_le_add_left (S.short _) _).trans hz))
    ((S.short _).trans (by omega))).mpr k
  rw [add_assoc] at e
  have hv : W.view (S.rep j + S.rep i) = W.view (S.rep (i+j)) := by
    rw [← S.plus,add_comm j]
  exact Eq.trans h (e.trans (W.merge (by omega) (by omega)
    ((W.add _ _).trans ((Nat.add_le_add (S.short _) (S.short _)).trans (by omega)))
    ((S.short _).trans (by omega)) rfl hv))

theorem scales (hr : 2*r ≤ W.radius) (n : ℕ) (i : V) :
    W.view (n • S.rep i) = W.view (S.rep (n • i)) := by
  induction n with
  | zero => simpa using S.zero.symm
  | succ n ih =>
    rw [succ_nsmul,succ_nsmul,S.plus]
    have hi := (S.short i).trans (show r ≤ W.radius by omega)
    exact W.merge ((W.scale _ _).trans hi) ((S.short _).trans (by omega)) hi hi ih rfl

theorem match_scale {x y : G} {i : V} (hx : W.size x ≤ W.radius)
    (hy : W.size y+r ≤ W.radius) (hr : 2*r ≤ W.radius) (n : ℕ)
    (h : S.Match x y i) : S.Match (n • x) (n • y) (n • i) := by
  have e := W.linear n _ _ hx
    ((W.add y (S.rep i)).trans ((Nat.add_le_add_left (S.short _) _).trans hy)) h
  rw [smul_add] at e
  have hn := (W.scale n y).trans (show W.size y ≤ W.radius by omega)
  exact e.trans (W.merge hn hn ((W.scale _ _).trans ((S.short _).trans (by omega)))
    ((S.short _).trans (by omega)) rfl (S.scales hr n i))

end Space
end QIso.Entropy.Window
