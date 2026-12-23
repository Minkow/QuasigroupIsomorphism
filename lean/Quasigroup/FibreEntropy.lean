import Quasigroup.UniformLaw

/-! Conditional entropy on one occupied fibre. The fibre may be changed
locally without requiring a globally equivalent conditioning partition. -/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy.Law
variable {Ω Δ A B C D G : Type*} [Fintype Ω] [Fintype Δ] (μ : Law Ω) (ν : Law Δ)

def onBlock (X : Ω → A) (T : Ω → B) (a : Ω) :=
  (μ.given T a).ent (fun x => X x.val)

theorem onBlock_avg (X : Ω → A) (T : Ω → B) :
    μ.avg (μ.onBlock X T) = μ.cond X T := (μ.cond_avg X T).symm

theorem onBlock_nonneg (X : Ω → A) (T : Ω → B) (a : Ω) : 0 ≤ μ.onBlock X T a :=
  (μ.given T a).ent_nonneg _

theorem onBlock_change (X : Ω → A) (T : Ω → B) (U : Ω → C) (a : Ω)
    (h : ∀ x, T a = T x ↔ U a = U x) :
    μ.onBlock X T a = μ.onBlock X U a := by
  let e : Block T a ≃ Block U a :=
    { toFun := fun x => ⟨x.val, (h _).mp x.property⟩
      invFun := fun x => ⟨x.val,(h _).mpr x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hm : μ.atMass T a = μ.atMass U a := by rw [atom,atom]; simp only [h]
  refine (μ.given T a).relabel (μ.given U a) e ?_ (fun _ _ => Iff.rfl)
  exact fun x => congrArg (μ.p x.val / ·) hm

theorem onBlock_fun (X : Ω → A) (Y : Ω → B) (T : Ω → C) (a : Ω)
    (h : ∀ x y, T a = T x → T a = T y → (X x = X y ↔ Y x = Y y)) :
    μ.onBlock X T a = μ.onBlock Y T a :=
  (μ.given T a).change (fun x y => h x.val y.val x.property y.property)

theorem onBlock_constant (X : Ω → A) (T : Ω → B) (a : Ω)
    (h : ∀ x, T a = T x → X x = X a) : μ.onBlock X T a = 0 := by
  have he : (fun x : Block T a => X x.val) = fun _ => X a :=
    funext fun x => h x.val x.property
  rw [onBlock,he,constant]

theorem onBlock_prod (F : Ω × Δ → C) (X : Ω → A) (Y : Δ → B) (a : Ω) (b : Δ) :
    (μ.prod ν).onBlock F (fun w => (X w.1,Y w.2)) (a,b) =
      ((μ.given X a).prod (ν.given Y b)).ent (fun w => F (w.1.val,w.2.val)) :=
  (relabel _ _ (splitBlock X Y a b) (μ.split_p ν X Y a b) (fun _ _ => Iff.rfl)).symm

variable [AddCommGroup G]

theorem minus_min (X : Ω → G) (Y : Δ → G) :
    max (μ.ent X) (ν.ent Y) ≤ (μ.prod ν).ent (minus X Y) := by
  refine max_le (μ.noise_neg ν X Y) ?_
  have h := ν.noise_neg μ Y X
  have hh := μ.dR_comm ν X Y
  unfold dR at hh
  linarith

/-- No independence is needed between one variable and its own label. -/
theorem conditioned_minus (X : Ω → G) (Y : Δ → G)
    (Z : Ω → A) (T : Δ → B) (a : Ω) (b : Δ) :
    max (μ.onBlock X Z a) (ν.onBlock Y T b) ≤
      (μ.prod ν).onBlock (minus X Y) (fun w => (Z w.1,T w.2)) (a,b) := by
  rw [onBlock_prod]
  exact (μ.given Z a).minus_min (ν.given T b) (fun i => X i.val) (fun j => Y j.val)

theorem projected_distance {H : Type*} [AddCommGroup H] (φ : G →+ H) (X : Ω → G) :
    μ.dR μ (φ ∘ X) (φ ∘ X) ≤ μ.dR μ X X := by
  let Z := φ ∘ X
  let D := minus X X
  let T (w : Ω × Ω) := (Z w.1,Z w.2)
  let E := minus Z Z
  have h : μ.cond X Z ≤ (μ.prod μ).cond D T := by
    rw [← onBlock_avg,← onBlock_avg,← μ.left_avg μ (μ.onBlock X Z)]
    exact (μ.prod μ).avg_mono fun w => (le_max_left _ _).trans
      (μ.conditioned_minus μ X X Z Z w.1 w.2)
  have h' := h.trans ((μ.prod μ).cond_decreases D (Y := T) (Z := E) (fun _ _ e =>
    congrArg (fun a : H × H => a.1-a.2) e))
  have hx : Determines X Z := fun _ _ e => congrArg φ e
  have hd : Determines D E := by
    intro a b e
    simpa only [E,Z,D,minus,Function.comp_apply,map_sub] using congrArg φ e
  rw [cond,cond,μ.redundant hx,(μ.prod μ).redundant hd] at h'
  change μ.dR μ Z Z ≤ _
  unfold dR
  unfold E D at h'
  linarith

end QIso.Entropy.Law
