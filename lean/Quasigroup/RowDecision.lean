import Quasigroup.ProductScan

/-! The bounded product scan is an exact test on arbitrary seeds.
The chosen representatives have no effect on a successful scan. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Grow
open Set
universe u v w t
variable {α : Type u} {β : Type v} {σ : Type w} {τ : Type t} {arity : σ → ℕ}
    {P : Table α} {Q : Table β} {X A : Set α} {B : Set β} {f : α → β}

variable {g : α → β} {Y : Set β}

theorem certifies (h : RowMap P Q X Y g) (t : A ⊆ P.gen X) (same : EqOn f g A) :
    agrees P Q f A ∧ EqOn (lift P Q f A) g (more P A) := by
  have val : ∀ x : Letter A, read Q f x = g (read P id x) := by
    rintro (x|⟨x,y⟩)
    · exact same x.property
    exact (congrArg₂ Q.mul (same x.property) (same y.property)).trans
      (h.prod _ (t x.property) _ (t y.property)).symm
  have eq : agrees P Q f A := by
    intro x y
    rw [val,val]
    exact ⟨congrArg g, h.bij.injOn
      (lower (P.gen_closed X) t ⟨x,rfl⟩) (lower (P.gen_closed X) t ⟨y,rfl⟩)⟩
  refine ⟨eq,?_⟩
  rintro _ ⟨x,rfl⟩
  exact (eval eq x).trans (val x)

theorem necessary (h : RowMap P Q X Y g) (same : EqOn f g X) (n : ℕ) :
    EqOn (scan P Q X f n) g (layer P X n) ∧ agrees P Q (scan P Q X f n) (layer P X n) := by
  have eq : EqOn (scan P Q X f n) g (layer P X n) := by
    induction n with
    | zero => exact same
    | succ n ih => exact (certifies h (top P X n) ih).2
  exact ⟨eq,(certifies h (top P X n) eq).1⟩

variable (P Q) (c : Paint α arity τ) (d : Paint β arity τ)
    (e : α ≃ β) (X : Set α)

theorem decision [Finite α] [Finite β] :
    Test P Q c d e X ↔
      passes P Q X e (Nat.card α + 1) ∧
      Respects c d (scan P Q X e (Nat.card α)) (layer P X (Nat.card α)) := by
  constructor
  · rintro ⟨g,h,eq,b⟩
    refine ⟨fun n _ => (necessary h eq.symm n).2,fun i x hx => ?_⟩
    exact (b i x (fun j => top P X _ (hx j))).trans
      (congrArg (d i) (funext fun j => ((necessary h eq.symm _).1 (hx j)).symm))
  rintro ⟨a,b⟩
  obtain ⟨h,eq⟩ := row e.bijOn_image le_rfl (Nat.card_congr e).symm.le a
  rw [stationary P X le_rfl] at b
  exact ⟨_,h,eq,b⟩

end QIso.Glue.Grow
