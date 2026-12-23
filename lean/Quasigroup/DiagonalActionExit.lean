import Quasigroup.DiagonalActionLocal

/-! Remove all determinant restrictions on recursive calls. Every proposed subspace has the right dimension, and all proposed tuples remain independent. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.DiagonalAction
open Matrix Carry Wiring Wiring.Copies Finset
universe u v w t z
variable (B : Axis.{u}) {I : Type v} (A : I → Axis.{u}) {X : Type w}
  {d T W a n m : ℕ} {η ζ : ℝ}
open Energy Concentration
variable {R : Changes A → Prop}

def Names (d : ℕ) (η : ℝ) (P : AddAut B.V → Prop) :=
  ∃ (c : ℕ) (x : Fin c → B.V) (L : Finset (Fin c → B.V)),
    1 ≤ c ∧ (c:ℝ) ≤ η*d ∧ LinearIndependent (ZMod B.p) x ∧
    num L ≤ B.p*(2:ℝ)^(2*η*d*c) ∧ (∀ y ∈ L, LinearIndependent (ZMod B.p) y) ∧
    ∀ e, P e → e ∘ x ∈ L

def Split (d : ℕ) (η ζ : ℝ) (P : AddAut B.V → Prop) :=
  ∃ (L : Submodule (ZMod B.p) B.V) (M : Finset (Submodule (ZMod B.p) B.V)),
    (2:ℝ)^(η*d/2) ≤ Nat.card L ∧
    (2:ℝ)^(η*d) ≤ L.toAddSubgroup.index ∧
    num M ≤ B.p*(2:ℝ)^(ζ*d^2/16) ∧ (∀ W ∈ M, Nat.card W = Nat.card L) ∧
    ∀ e, P e → subImage B.p e L ∈ M

def Refine (d : ℕ) (η ζ : ℝ) (R : Changes A → Prop) :=
  ∃ t : Label I, Names (axis A t) d η (images A R t) ∨ Split (axis A t) d η ζ (images A R t)

theorem split_size (f : AddAut B.V) (L : Submodule (ZMod B.p) B.V) :
    Nat.card (subImage B.p f L) = Nat.card L := Median.size f L.toAddSubgroup

theorem restore_exit {S : Changes A → Prop}
    (u : Exit A d η ζ S) (s : ∀ g, reduced A R g → S g) : Refine A d η ζ R := by
  obtain ⟨t,u⟩ := u
  have l (g : AddAut (axis A t).V) (q : images A (reduced A R) t g) : images A S t g := by
    obtain ⟨v,j,rfl⟩ := q
    exact ⟨v,s _ j,rfl⟩
  refine ⟨t,?_⟩
  rcases u with ⟨c,x,L,m,i,y,b,e,q⟩|⟨L,M,i,j,b,q⟩
  · left
    let f := fun (v : AddAut (axis A t).V) (y : Fin c → (axis A t).V) => v ∘ y
    refine ⟨c,x,expand A t L f,m,i,y,?_,?_,?_⟩
    · have y := (expand_limit A t L f).trans (mul_le_mul_of_nonneg_left b (by positivity))
      rw [← characteristic (A t.1) t.2] at y
      exact y
    · intro y hy
      obtain ⟨⟨r,w⟩,a,rfl⟩ := mem_image.mp hy
      exact Numbering.eval_move _ (e _ (mem_product.mp a).2)
    intro v h
    obtain ⟨r,w,m,rfl⟩ := localize A h
    exact mem_image.mpr ⟨(r,w ∘ x),mem_product.mpr ⟨mem_univ _,q _ (l _ m)⟩,rfl⟩
  right
  let D := expand A t M (subImage (axis A t).p)
  refine ⟨L,D.filter (fun W => Nat.card W = Nat.card L),i,j,?_,
    fun _ h => (mem_filter.mp h).2,?_⟩
  · refine le_trans (Nat.cast_le.mpr (card_filter_le D _)) ?_
    have y := (expand_limit A t M (subImage (axis A t).p)).trans
      (mul_le_mul_of_nonneg_left b (by positivity))
    rw [← characteristic (A t.1) t.2] at y
    exact y
  intro v h
  refine mem_filter.mpr ⟨?_,split_size _ _ _⟩
  obtain ⟨r,w,m,rfl⟩ := localize A h
  exact mem_image.mpr ⟨(r,subImage _ w L),mem_product.mpr ⟨mem_univ _,q _ (l _ m)⟩,
    (sub_mul (axis A t) _ _ _).symm⟩

end QIso.DiagonalAction

