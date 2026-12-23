import Quasigroup.BitTable

/-! The role test uses only the fourth corner of a rectangle. In particular
the orientation and the two bit labels are immaterial. -/
namespace QIso.Binary
open Function

def Rect {L : Type*} (P : L → L → L) (a b : L) :=
  ∀ x y, P a x = P b y → P a y = P b x

theorem rect_relabel {L : Type*} {P Q : L → L → L} {r c s : Equiv.Perm L}
    (h : ∀ x y, s (P x y) = Q (r x) (c y)) (a b : L) :
    Rect P a b ↔ Rect Q (r a) (r b) := by
  constructor
  · intro hr x y hh
    obtain ⟨u,rfl⟩ := c.surjective x
    obtain ⟨v,rfl⟩ := c.surjective y
    rw [← h, ← h] at hh ⊢
    exact congrArg s (hr _ _ (s.injective hh))
  · intro hr x y hh
    apply s.injective
    rw [h,h]
    exact hr _ _ (by rw [← h,← h,hh])

variable {V : Type*} [AddCommGroup V] [Module K V]

theorem parallel (x u y v : V) : x+u = y+v ↔ x+y = u+v := by
  rw [← pair, add_add_add_comm, pair]

theorem rect_op (w : V → V → K) (a b : Label V) :
    Rect (op w) a b ↔ ∀ u v, a.1 + u = b.1 + v →
      w a.1 u + w b.1 v = w a.1 v + w b.1 u := by
  have eq (x y : Label V) (h : a.1+x.1 = b.1+y.1) :
      op w a x = op w b y ↔ a.2 + x.2 + (b.2 + y.2) = w a.1 x.1 + w b.1 y.1 := by
    rw [op, op, Prod.mk.injEq, and_iff_right h, parallel (a.2+x.2)]
  have flip (u v : V) (h : a.1+u = b.1+v) : a.1+v = b.1+u := by
    rw [parallel, add_comm v, ← parallel]
    exact h
  have cross (x y : K) : a.2+x+(b.2+y) = a.2+y+(b.2+x) := by abel
  constructor
  · intro hr u v huv
    let d := a.2 + w a.1 u + w b.1 v
    let x : Label V := (u,0)
    let y : Label V := (v,b.2+d)
    have he : op w a x = op w b y := by
      apply (eq _ _ huv).mpr
      simp only [x, y, d, add_zero, cancel, ← add_assoc]
    have h₁ := (eq _ _ huv).mp he
    have h₂ := (eq _ _ (flip _ _ huv)).mp (hr x y he)
    exact h₁.symm.trans ((cross _ _).trans h₂)
  · intro hr x y he
    have hxy : a.1 + x.1 = b.1 + y.1 := congrArg Prod.fst he
    apply (eq _ _ (flip _ _ hxy)).mpr
    exact (cross _ _).symm.trans (((eq _ _ hxy).mp he).trans (hr _ _ hxy))

variable [DecidableEq V]

theorem row_rect (f : V → K) (a b : Label V) :
    Rect (mul f) a b ↔ f a.1 = f b.1 := by
  rw [mul, rect_op]
  constructor
  · intro h
    by_cases ha : a.1 = b.1
    · rw [ha]
    · have he := h a.1 b.1 (by rw [twice, twice])
      simpa [twist, ha, Ne.symm ha] using he
  · intro he u v hv
    have hu : a.1 = u ↔ b.1 = v := by rw [← pair, hv, pair]
    have hw : a.1 = v ↔ b.1 = u := by
      have hp : a.1 + v = b.1 + u := by rw [parallel, add_comm v, ← parallel, hv]
      rw [← pair, hp, pair]
    simp only [twist, hu, hw, he, twice]

def Aperiodic (f : V → K) := ∀ h, (∀ x, f x = f (x+h)) → h = 0

theorem sym_rect {f : V → K} (hn : Aperiodic f) (a b : Label V) :
    Rect (solve f) a b ↔ (a.1 = 0 ↔ b.1 = 0) := by
  rw [solve, rect_op]
  by_cases ha : a.1 = 0
  · by_cases hb : b.1 = 0
    · simp [ha,hb,add_comm]
    · simp only [ha,hb,if_true,if_false,zero_add,add_zero,iff_false,not_true_eq_false,iff_false]
      intro h
      exact hb (hn b.1 fun x => h _ _ (by rw [add_comm x]; simp))
  · by_cases hb : b.1 = 0
    · simp only [ha,hb,if_true,if_false,zero_add,iff_true,iff_false]
      intro h
      exact ha (hn a.1 fun x => h _ _ (by rw [add_comm x]; simp))
    · simp [ha,hb]

end QIso.Binary
