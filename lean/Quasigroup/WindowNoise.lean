import Quasigroup.Window

/-! Passing entropy inequalities through a bounded observation map.
The masks are actual independent variables. Only their *observations*
are used to compare two different sums. -/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy.Window
open Law Prob
variable {Ω Δ Λ G : Type*} [AddCommGroup G] (W : Window G)
  [Fintype Ω] [Fintype Δ] [Fintype Λ] (μ : Law Ω) (ν : Law Δ) (τ : Law Λ)
  {r s t : ℕ}

theorem noise_cond {X : Ω → G} {Y : Δ → G} (hX : W.Fits X r) (hY : W.Fits Y s)
    (hr : r ≤ W.radius) (hs : s ≤ W.radius) :
    (μ.prod ν).cond (W.see (plus X Y)) (fun w => Y w.2) = μ.ent (W.see X) := by
  rw [Law.cond, ignore_left]
  have h : (μ.prod ν).joint (W.see (plus X Y)) (fun w => Y w.2) =
      (μ.prod ν).ent (fun w => (W.see X w.1,Y w.2)) := by
    apply Law.change
    intro a b
    simp only [see,Function.comp_apply,plus,Prod.mk.injEq]
    by_cases e : Y a.2 = Y b.2
    · rw [e,W.translate _ _ _ ((hX _).trans hr) ((hX _).trans hr) ((hY _).trans hs)]
    · simp [e]
  rw [h,independence,add_sub_cancel_right]

theorem triangle {X Y : Ω → G} {Z : Δ → G}
    (hX : W.Fits X r) (hY : W.Fits Y s) (hZ : W.Fits Z t)
    (cap : max r s + t ≤ W.radius) :
    μ.ent (W.see (X-Y)) + ν.ent (W.see Z) ≤
    (μ.prod ν).ent (W.see (plus X Z)) + (μ.prod ν).ent (W.see (plus Y Z)) := by
  let T (w : Ω × Δ) := w.1
  let D (w : Ω × Δ) := W.see (X-Y) w.1
  let V (w : Ω × Δ) := (W.see (plus X Z) w,W.see (plus Y Z) w)
  have h₁ : Determines V D := by
    intro a b h
    have hx (w : Ω × Δ) : W.size (plus X Z w) ≤ W.radius :=
      (W.add _ _).trans ((Nat.add_le_add (hX _) (hZ _)).trans (by omega))
    have hy (w : Ω × Δ) : W.size (plus Y Z w) ≤ W.radius :=
      (W.add _ _).trans ((Nat.add_le_add (hY _) (hZ _)).trans (by omega))
    have e := W.difference (hx a) (hx b) (hy a) (hy b)
      (congrArg Prod.fst h) (congrArg Prod.snd h)
    simpa only [plus,add_sub_add_right_eq_sub] using e
  have h₂ : Determines T D := fun _ _ e => congrArg (W.see (X-Y)) e
  have h₃ : (μ.prod ν).cond V T = ν.ent (W.see Z) := by
    have he : (μ.prod ν).joint V T = (μ.prod ν).ent (fun w => (w.1,W.see Z w.2)) := by
      apply Law.change
      intro a b
      simp only [V,T,see,Function.comp_apply,plus,Prod.mk.injEq]
      by_cases e : a.1 = b.1
      · rw [e,add_comm (X b.1),add_comm (X b.1) (Z b.2),add_comm (Y b.1),
          add_comm (Y b.1) (Z b.2)]
        have hz₁ := (hZ a.2).trans (show t ≤ W.radius by omega)
        have hz₂ := (hZ b.2).trans (show t ≤ W.radius by omega)
        rw [W.translate _ _ _ hz₁ hz₂ ((hX _).trans (by omega)),
            W.translate _ _ _ hz₁ hz₂ ((hY _).trans (by omega))]
        simp
      · simp [e]
    change (μ.prod ν).joint V T - (μ.prod ν).ent (fun w => id w.1) = _
    rw [he,μ.ignore_right ν id]
    change (μ.prod ν).ent (fun w => (id w.1,W.see Z w.2)) - _ = _
    rw [μ.independence ν id (W.see Z)]
    ring
  have h := (μ.prod ν).triangle_core (W.see (plus X Z)) (W.see (plus Y Z)) T D h₁ h₂
  change (μ.prod ν).ent D + (μ.prod ν).cond V T ≤ _ at h
  rw [h₃] at h
  unfold D at h
  rwa [ignore_right] at h

theorem submod {X : Ω → G} {Y : Δ → G} {Z : Λ → G}
    (hX : W.Fits X r) (hY : W.Fits Y s) (hZ : W.Fits Z t)
    (cap : r+s+t ≤ W.radius) :
    ((μ.prod ν).prod τ).ent (W.see (plus (plus X Y) Z)) + ν.ent (W.see Y) ≤
      (μ.prod ν).ent (W.see (plus X Y)) + (ν.prod τ).ent (W.see (plus Y Z)) := by
  let base := (μ.prod ν).prod τ
  let U (w : (Ω × Δ) × Λ) := (W.see (plus X Y) w.1,Z w.2)
  let V (w : (Ω × Δ) × Λ) := (X w.1.1,W.see (plus Y Z) (w.1.2,w.2))
  let S := W.see (plus (plus X Y) Z)
  have hxy (w : Ω × Δ) : W.size (X w.1 + Y w.2) ≤ W.radius :=
    (W.add _ _).trans ((Nat.add_le_add (hX _) (hY _)).trans (by omega))
  have hyz (a : Δ) (b : Λ) : W.size (Y a + Z b) ≤ W.radius :=
    (W.add _ _).trans ((Nat.add_le_add (hY _) (hZ _)).trans (by omega))
  have hU : Determines U S := by
    intro x y he
    exact W.merge (hxy x.1) (hxy y.1) ((hZ x.2).trans (by omega))
      ((hZ y.2).trans (by omega)) (congrArg Prod.fst he) (congrArg W.view (congrArg Prod.snd he))
  have hV : Determines V S := by
    intro x y he
    simp only [S,see,plus,Function.comp_apply,add_assoc]
    exact W.merge ((hX _).trans (by omega)) ((hX _).trans (by omega))
      (hyz _ _) (hyz _ _) (congrArg W.view (congrArg Prod.fst he)) (congrArg Prod.snd he)
  have subs := base.submod hU hV
  have hj : base.joint U V = base.ent (fun w => ((X w.1.1,W.see Y w.1.2),Z w.2)) := by
    apply base.change
    intro a b
    simp only [Prod.mk.injEq,U,V,plus,see,Function.comp_apply]
    have h₁ := (hY a.1.2).trans (show s ≤ W.radius by omega)
    have h₂ := (hY b.1.2).trans (show s ≤ W.radius by omega)
    constructor
    · rintro ⟨⟨_,hz⟩,hx,e⟩
      rw [hz,W.translate _ _ _ h₁ h₂ ((hZ _).trans (by omega))] at e
      exact ⟨⟨hx,e⟩,hz⟩
    · rintro ⟨⟨hx,hy⟩,hz⟩
      rw [hx,hz,add_comm (X b.1.1),add_comm (X b.1.1) (Y b.1.2)]
      exact ⟨⟨(W.translate _ _ _ h₁ h₂ ((hX _).trans (by omega))).mpr hy,rfl⟩,rfl,
        (W.translate _ _ _ h₁ h₂ ((hZ _).trans (by omega))).mpr hy⟩
  have hv : base.ent V = μ.ent X + (ν.prod τ).ent (W.see (plus Y Z)) := by
    rw [μ.regroup ν τ V]
    exact μ.independence _ X (W.see (plus Y Z))
  have hu : base.ent U = (μ.prod ν).ent (W.see (plus X Y)) + τ.ent Z :=
    (μ.prod ν).independence τ _ _
  rw [hj,hu,hv,(μ.prod ν).independence τ (fun w => (X w.1,W.see Y w.2)) Z,
    μ.independence ν X (W.see Y)] at subs
  unfold base S at subs
  linarith

end QIso.Entropy.Window
