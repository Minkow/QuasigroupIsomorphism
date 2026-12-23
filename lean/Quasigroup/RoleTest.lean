import Quasigroup.Unpad
import Quasigroup.BitDescend

/-! A role invariant that uses no sizes, ordinals, or matrix representations.
A label is thin if at most one *other* label closes every rectangle with it. -/
namespace QIso.Binary
open Function

def Thin {L : Type*} (P : L → L → L) (a : L) :=
  ∀ b c, Rect P a b → Rect P a c → b ≠ a → c ≠ a → b = c

theorem thin_move {L : Type*} {P Q : L → L → L} {r c s : Equiv.Perm L}
    (h : ∀ x y, s (P x y) = Q (r x) (c y)) (a : L) (ha : Thin P a) : Thin Q (r a) := by
  intro b d hb hd h₁ h₂
  obtain ⟨b,rfl⟩ := r.surjective b
  obtain ⟨d,rfl⟩ := r.surjective d
  exact congrArg r (ha _ _ ((rect_relabel h _ _).mpr hb) ((rect_relabel h _ _).mpr hd)
    (fun e => h₁ (congrArg r e)) (fun e => h₂ (congrArg r e)))

theorem thick {V : Type*} {P : Label V → Label V → Label V} {a : Label V}
    {y : V} (h : y ≠ a.1) (he : ∀ i, Rect P a (y,i)) : ¬ Thin P a := by
  intro ht
  have hh (i : K) : (y,i) ≠ a := fun e => h (congrArg Prod.fst e)
  exact zero_ne_one (congrArg Prod.snd (ht (y,0) (y,1) (he _) (he _) (hh _) (hh _)))

variable {V : Type*} [AddCommGroup V] [Module K V] [DecidableEq V]

theorem thin_iff (f : V → K) (a : Label (Pad V)) :
    Thin (solve (padded f)) a ↔ a.1 = 0 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨y,_,hy,hx,_⟩ := spare a.1 0
    exact thick hx (fun i => (sym_rect (no_period f) a (y,i)).mpr
      ⟨fun he => (hn he).elim, fun he => (hy he).elim⟩) h
  · intro ha b c hb hc h₁ h₂
    have hb' := ((sym_rect (no_period f) _ _).mp hb).mp ha
    have hc' := ((sym_rect (no_period f) _ _).mp hc).mp ha
    have hne₁ : b.2 ≠ a.2 := fun e => h₁ (Prod.ext (hb'.trans ha.symm) e)
    have hne₂ : c.2 ≠ a.2 := fun e => h₂ (Prod.ext (hc'.trans ha.symm) e)
    exact Prod.ext (hb'.trans hc'.symm)
      ((show ∀ x y z : K, x ≠ z → y ≠ z → x = y by decide) _ _ _ hne₁ hne₂)

theorem row_thick {g : V → K} (hg : Nonconstant g) (a : Label (Pad V)) :
    ¬ Thin (mul (padded g)) a := by
  obtain ⟨y,hne,he⟩ := padded_many hg a.1
  exact thick hne fun i => (row_rect _ _ _).mpr he.symm

theorem role_obstruction (f : V → K) {g : V → K} (hg : Nonconstant g)
    (r c s : Equiv.Perm (Label (Pad V))) :
    ¬ ∀ z x, c (solve (padded f) z x) = mul (padded g) (s z) (r x) := by
  intro h
  exact row_thick hg (s (0,0)) (thin_move h (0,0) ((thin_iff f _).mpr rfl))

/-- All six role assignments. Each relabelling is attached to a source
set and follows that set to its destination. -/
def Paratopy {L : Type*} (P Q : Table L) (r c s : Equiv.Perm L) : Prop :=
  (∀ x y, s (P.mul x y) = Q.mul (r x) (c y)) ∨
  (∀ x y, s (P.mul x y) = Q.mul (c y) (r x)) ∨
  (∀ x y, c y = Q.mul (s (P.mul x y)) (r x)) ∨
  (∀ x y, c y = Q.mul (r x) (s (P.mul x y))) ∨
  (∀ x y, r x = Q.mul (s (P.mul x y)) (c y)) ∨
  (∀ x y, r x = Q.mul (c y) (s (P.mul x y)))

theorem no_extra_roles (f : V → K) {g : V → K} (hg : Nonconstant g)
    (r c s : Equiv.Perm (Label (Pad V))) :
    Paratopy (table (padded f)) (table (padded g)) r c s ↔
      (table (padded f)).Isotopy (table (padded g)) r c s := by
  unfold Paratopy
  simp only [table]
  refine ⟨fun h => ?_, Or.inl⟩
  rcases h with h|h|h|h|h|h
  · exact h
  · exact fun x y => (h x y).trans (comm _ _ _)
  · exact (role_obstruction f hg r c s
      (fun z x => by rw [h, solve_left])).elim
  · exact (role_obstruction f hg r c s
      (fun z x => by rw [h, solve_left, comm])).elim
  · exact (role_obstruction f hg c r s
      (fun z y => by rw [h, comm (padded f), solve_left])).elim
  · exact (role_obstruction f hg c r s
      (fun z y => by rw [h, comm (padded f), solve_left, comm])).elim

theorem zero_symbols {f g : V → K} {r c s : Equiv.Perm (Label (Pad V))}
    (h : (table (padded f)).Isotopy (table (padded g)) r c s) :
    ∀ b, (s (0,b)).1 = 0 := by
  have hm (z x : Label (Pad V)) :
      c (solve (padded f) z x) = solve (padded g) (s z) (r x) := by
    symm
    apply (solve_eq _ _ _ _).mpr
    have hw := h x (solve (padded f) z x)
    change s (mul _ _ _) = mul _ _ _ at hw
    rw [solve_left] at hw
    exact hw.symm
  exact fun b => (thin_iff g _).mp (thin_move hm _ ((thin_iff f (0,b)).mpr rfl))

end QIso.Binary
