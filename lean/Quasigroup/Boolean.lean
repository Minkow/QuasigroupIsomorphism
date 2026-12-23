import Quasigroup.RoleTest

/-! Decision and transporter reductions from binary linear equivalence.
The original functions need not vanish at zero. -/
namespace QIso.Binary

variable {V : Type*} [AddCommGroup V] [Module K V] [DecidableEq V] [Finite V]

theorem isotopy_linear {f g : V → K} (h0 : f 0 = g 0)
    {r c s : Equiv.Perm (Label (Pad V))}
    (h : (table (padded f)).Isotopy (table (padded g)) r c s) :
    ∃ A : Pad V ≃ₗ[K] Pad V, (∀ z : Label (Pad V), (s z).1 = A z.1) ∧
      (∀ z, f z.1.1 = g (A z).1.1) := by
  obtain ⟨A,t,hr,_,hs⟩ := descend h (zero_symbols h)
  have he (x y : Pad V) : padded f x = padded f y ↔ padded g (A x+t) = padded g (A y+t) := by
    have hm := rect_relabel (P := mul (padded f)) (Q := mul (padded g)) (r := r) (c := c)
      (s := s) h (x,0) (y,0)
    rw [row_rect, row_rect, hr, hr] at hm
    exact hm
  have ht := pin_translation f g A t (fun x y => (he x y).mp)
  simp only [ht, add_zero] at he
  exact ⟨A,hs,depuncture h0 A he⟩

theorem isotopy_iff {f g : V → K} (h0 : f 0 = g 0) :
    (∃ r c s, (table (padded f)).Isotopy (table (padded g)) r c s) ↔ ∃ A, Carries f g A := by
  constructor
  · rintro ⟨r,c,s,h⟩
    obtain ⟨A,_,ha⟩ := isotopy_linear h0 h
    exact unpad f g A ha
  · rintro ⟨A,h⟩
    exact ⟨lift (padLift A),lift (padLift A),lift (padLift A),lift_iso (lift_carries h)⟩

theorem main_class_iff {f g : V → K} (h0 : f 0 = g 0) (hg : Nonconstant g) :
    (∃ r c s, Paratopy (table (padded f)) (table (padded g)) r c s) ↔ ∃ A, Carries f g A := by
  simp only [no_extra_roles f hg]
  exact isotopy_iff h0

/-- Fixing the two padding vectors in the action on symbol pairs. -/
def FixPad (s : Equiv.Perm (Label (Pad V))) : Prop :=
  (s (((0,1),0),0)).1 = ((0,1),0) ∧ (s (((0,0),1),0)).1 = ((0,0),1)

omit [Finite V] [DecidableEq V] in
theorem axis (A : Pad V ≃ₗ[K] Pad V)
    (h₁ : A ((0,1),0) = ((0,1),0)) (h₂ : A ((0,0),1) = ((0,0),1)) (x y : K) :
    A ((0,x),y) = ((0,x),y) := by
  rcases two x with rfl | rfl <;> rcases two y with rfl | rfl
  · exact map_zero A
  · exact h₂
  · exact h₁
  · have hs : (((0,1),0) : Pad V) + ((0,0),1) = ((0,1),1) := by ext <;> simp
    rw [← hs, map_add, h₁, h₂]

/-- Exact image of the marked transporter. This is a statement for each
underlying linear map, not only nonemptiness of the two sets. -/
theorem marked_image {f g : V → K} (h0 : f 0 = g 0) (B : V ≃ₗ[K] V) :
    Carries f g B ↔ ∃ r c s, (table (padded f)).Isotopy (table (padded g)) r c s ∧
      FixPad s ∧ ∀ x : V, (s (((x,0),0),0)).1.1.1 = B x := by
  constructor
  · intro h
    let e := lift (padLift B)
    exact ⟨e,e,e,lift_iso (lift_carries h),
      ⟨by change ((B 0,1),0) = _; rw [map_zero], by change ((B 0,0),1) = _; rw [map_zero]⟩,
      fun _ => rfl⟩
  · rintro ⟨r,c,s,h,_,he⟩
    obtain ⟨A,hs,ha⟩ := isotopy_linear h0 h
    intro x
    have hx := ha ((x,0),0)
    have hh := he x
    rw [hs] at hh
    exact hx.trans (congrArg g hh)

/-- Every marked isotopy induces an invertible change of basis on the quotient. -/
theorem marked_surjects {f g : V → K} (h0 : f 0 = g 0)
    {r c s : Equiv.Perm (Label (Pad V))}
    (h : (table (padded f)).Isotopy (table (padded g)) r c s) (hm : FixPad s) :
    ∃ B : V ≃ₗ[K] V, Carries f g B ∧ ∀ z, (s z).1.1.1 = B z.1.1.1 := by
  obtain ⟨A,hs,ha⟩ := isotopy_linear h0 h
  obtain ⟨h₁,h₂⟩ := hm
  rw [hs] at h₁ h₂
  let P : V →+ V :=
    { toFun x := (A ((x,0),0)).1.1
      map_zero' := by change (A 0).1.1 = _; simp
      map_add' x y := by
        have ht : ((x+y,0),0) = (((x,0),0) : Pad V) + ((y,0),0) := by simp
        rw [ht,map_add]; rfl }
  have hp (w : Pad V) : (A w).1.1 = P w.1.1 := by
    have he : w = ((w.1.1,0),0) + ((0,w.1.2),w.2) := by ext <;> simp
    calc
      _ = (A (((w.1.1,0),0) + ((0,w.1.2),w.2))).1.1 :=
        congrArg (fun t : Pad V => (A t).1.1) he
      _ = _ := by rw [map_add, axis A h₁ h₂]; simp; rfl
  have ho : Function.Surjective P := by
    intro x
    obtain ⟨w,hw⟩ := A.surjective ((x,0),0)
    exact ⟨w.1.1, (hp w).symm.trans (congrArg (fun t : Pad V => t.1.1) hw)⟩
  let B := LinearEquiv.ofBijective (P.toZModLinearMap 2)
    (show Function.Bijective P from ⟨Finite.injective_iff_surjective.mpr ho, ho⟩)
  exact ⟨B, fun x => ha ((x,0),0), fun z => by rw [hs]; exact hp _⟩

omit [AddCommGroup V] [Module K V] [DecidableEq V] [Finite V] in
theorem padded_size [Fintype V] : Fintype.card (Label (Pad V)) = 8 * Fintype.card V := by
  simp only [Label, Pad, K, Fintype.card_prod, ZMod.card]
  omega

end QIso.Binary
