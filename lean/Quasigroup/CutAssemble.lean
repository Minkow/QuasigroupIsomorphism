import Quasigroup.CutReduced

/-! Restriction to the common block kernel, simultaneous restriction of the primitive rows and a final trimming of the independent factors. Every map is onto and all layers of the kernel remain soluble. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cut
open Subgroup Factors Separation Moving
universe u v w z
variable {G : Type u} [Group G] {W : Type v} [Group W] {f : G →* W}
  {H U V : Subgroup G} {m n : ℕ}

variable [Finite W] (H : Subgroup W) {I : Type w} (B : I → Block.{v,v} H m)
  (s : Separates B) {J : Finset I} (e : Choice (read B) J)
  {Y : J → Type z} [∀ i, Group (Y i)] (A : ∀ i : J, Section (B i.val).R (Y i))

def classical (s : Separates B) (e : Choice (read B) J) (A : ∀ i : J, Section (B i.val).R (Y i)) : Section W (∀ j : J, Y j) :=
  ((Section.restrict H).thenCut (reduced B s e)).thenCut (Section.family A)

theorem classical_exact : (classical H B s e A).domain.index =
    H.index * (residual m (⊤ : Subgroup H)).index * ∏ j : J, (A j).domain.index := by
  rw [classical,Section.multiply,Section.multiply,Section.exact_price]
  rfl

theorem classical_price [Fintype I] : (classical H B s e A).domain.index ≤
    H.index * (∏ i, price B i) * ∏ j : J, (A j).domain.index := by
  rw [classical_exact]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (cost B s))

variable (f : G →* W) (onto : Function.Surjective f) (ok : IsSolvable f.ker)

def through_flag (s : Separates B) (e : Choice (read B) J)
    (A : ∀ i : J, Section (B i.val).R (Y i)) (f : G →* W) (onto : Function.Surjective f)
    (ok : IsSolvable f.ker) : Section G (∀ j : J, Y j) :=
  (Section.reduce f onto ok).thenCut (classical H B s e A)

theorem flag_price [Fintype I] :
    (through_flag H B s e A f onto ok).domain.index ≤
      H.index * (∏ i, price B i) * ∏ j : J, (A j).domain.index := by
  rw [through_flag,Section.multiply]
  change (⊤ : Subgroup G).index * _ ≤ _
  rw [index_top,one_mul]
  exact classical_price H B s e A

end QIso.Cut

