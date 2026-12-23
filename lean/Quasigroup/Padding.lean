import Quasigroup.Rectangles

/-! Two free binary coordinates and one exceptional point. Short
differences replace both the support sum and all congruence counts. -/
namespace QIso.Binary

abbrev Pad (V : Type*) := (V × K) × K

variable {V : Type*} [AddCommGroup V] [Module K V] [DecidableEq V]

def padded (f : V → K) (x : Pad V) := f x.1.1 + if x = 0 then 1 else 0

def Nonconstant (f : V → K) := ∃ x, f x ≠ f 0

def Many (f : V → K) := ∀ x, ∃ y, y ≠ x ∧ f y = f x

omit [Module K V] [DecidableEq V] in
theorem spare (a b : Pad V) :
    ∃ w : Pad V, w.1.1 = 0 ∧ w ≠ 0 ∧ w ≠ a ∧ w ≠ b := by
  let c : Pad V := ((0,1),0)
  let d : Pad V := ((0,0),1)
  let e : Pad V := ((0,1),1)
  have hc : c ≠ 0 := by simp [c, Prod.ext_iff]
  have hd : d ≠ 0 := by simp [d, Prod.ext_iff]
  have he : e ≠ 0 := by simp [e, Prod.ext_iff]
  have hcd : c ≠ d := by simp [c,d]
  have hce : c ≠ e := by simp [c,e]
  have hde : d ≠ e := by simp [d,e]
  by_cases ha : c = a
  · subst a
    by_cases hb : d = b
    · subst b
      exact ⟨e,rfl,he,hce.symm,hde.symm⟩
    · exact ⟨d,rfl,hd,hcd.symm,hb⟩
  by_cases hb : c = b
  · subst b
    by_cases ha' : d = a
    · subst a
      exact ⟨e,rfl,he,hde.symm,hce.symm⟩
    · exact ⟨d,rfl,hd,ha',hcd.symm⟩
  exact ⟨c,rfl,hc,ha,hb⟩

omit [Module K V] in
theorem padded_zero (f : V → K) : padded f 0 = f 0 + 1 := by simp [padded]

omit [Module K V] in
theorem padded_off (f : V → K) {x : Pad V} (h : x ≠ 0) : padded f x = f x.1.1 := by
  simp [padded, h]

omit [Module K V] in
theorem padded_many {f : V → K} (hf : Nonconstant f) : Many (padded f) := by
  intro x
  by_cases hx : x = 0
  · subst x
    obtain ⟨y,hy⟩ := hf
    have hn : ((y,0),0) ≠ (0:Pad V) := fun he => hy (congrArg f (congrArg (fun x : Pad V => x.1.1) he))
    refine ⟨((y,0),0), hn, ?_⟩
    rw [padded_off _ hn, padded_zero]
    change f y = f 0 + 1
    rcases two (f y) with h|h <;> rcases two (f 0) with t|t <;> rw [h,t] at hy ⊢ <;>
      first | exact (hy rfl).elim | decide
  by_cases hv : x.1.1 = 0
  · obtain ⟨w,hw,hz,hx',_⟩ := spare x 0
    exact ⟨w,hx',by rw [padded_off _ hz, padded_off _ hx, hw, hv]⟩
  have h1 : (x.1, x.2+1) ≠ (0:Pad V) := fun h => hv (congrArg (fun y : Pad V => y.1.1) h)
  exact ⟨(x.1,x.2+1), fun h => one_ne_zero (add_left_cancel
    ((show x.2+1 = x.2 from congrArg Prod.snd h).trans (add_zero x.2).symm)),
    by rw [padded_off _ h1, padded_off _ hx]⟩

omit [Module K V] in
/-- A nonzero difference of the padded word supported on at most two
specified points must change the value at the origin. -/
theorem pinned (f : V → K) {k : Pad V} (hk : k ≠ 0) (a b : Pad V)
    (h : ∀ x, x ≠ a → x ≠ b → padded f x = padded f (x+k)) :
    padded f 0 ≠ padded f k := by
  have he : f 0 = f k.1.1 := by
    by_cases hv : k.1.1 = 0
    · rw [hv]
    obtain ⟨w,hw,hz,ha,hb⟩ := spare a b
    have h1 : (w+k).1.1 = k.1.1 := by simp [hw]
    have hn : w+k ≠ 0 := fun ht => hv (h1.symm.trans (congrArg (fun z : Pad V => z.1.1) ht))
    have ho := h w ha hb
    rw [padded_off _ hz, padded_off _ hn, hw, h1] at ho
    exact ho
  rw [padded_zero, padded_off _ hk, ← he]
  simp

omit [Module K V] in
theorem no_period (f : V → K) : Aperiodic (padded f) := by
  intro k h
  by_contra hk
  exact pinned f hk 0 0 (fun x _ _ => h x) (by simpa using h 0)

theorem sparse_difference (f : V → K) {k : Pad V} (hk : k.1.1 = 0) (x : Pad V)
    (hx : x ≠ 0) (hx' : x ≠ k) : padded f x = padded f (x+k) := by
  rw [padded_off _ hx, padded_off _ (mt (pair x k).mp hx')]
  simp [hk]

/-- Even equality up to a global interchange of colours forces the
translation to be zero. Only one spare nonzero padding direction is needed. -/
theorem pin_translation (f g : V → K) (A : Pad V ≃ₗ[K] Pad V) (t : Pad V)
    (h : ∀ x y, padded f x = padded f y → padded g (A x + t) = padded g (A y + t)) :
    t = 0 := by
  by_contra ht
  obtain ⟨k,hk,hz,hx,_⟩ := spare (A.symm t) 0
  have hn : A k ≠ 0 := by simpa using hz
  have hh (w : Pad V) (h1 : w ≠ t) (h2 : w ≠ A k + t) :
      padded g w = padded g (w + A k) := by
    let x := A.symm (w+t)
    have he : A x + t = w := by simp [x]
    have ha : x ≠ 0 := fun h0 => h1 (he.symm.trans (by rw [h0, map_zero, zero_add]))
    have hb : x ≠ k := fun h0 => h2 (he.symm.trans (by rw [h0]))
    have hm := h x (x+k) (sparse_difference f hk x ha hb)
    rw [map_add, add_right_comm (A x), he] at hm
    exact hm
  have hkt : A k + t ≠ 0 := mt (pair (A k) t).mp (fun e => hx (A.injective (by simpa using e)))
  exact pinned g hn _ _ hh (by simpa using hh 0 (Ne.symm ht) hkt.symm)

end QIso.Binary
