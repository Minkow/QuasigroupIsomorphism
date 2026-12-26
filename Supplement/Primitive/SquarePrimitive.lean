import Supplement.Primitive.SquareAction

/-!
# Primitivity of the square

Let U be an overgroup of the stabilizer of (x,x). Its intersection
with the first copy is either all of G or just the stabilizer of x.
In the second case both coordinates of every base element of U
normalize this stabilizer, which we require to be self-normalizing.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Primitive
open Subgroup Equiv Diagonal Factors Overlap
universe u v
variable {G T : Type u} [Group G] [Group T] {n r : ℕ}
variable {f : T →* G}
namespace Square
open SemidirectProduct
open MulAction
variable {X : Type u} [MulAction G X]

variable {U : Subgroup (W G)}
attribute [local instance] action

theorem complete (t : turn G ∈ U) (l : U.comap leftCopy = ⊤) : U = ⊤ := by
  have v (a : G) : leftCopy a ∈ U := (U.comap leftCopy).eq_top_iff'.mp l a
  have b (a c : G) : base a c ∈ U := by
    rw [base_forms,←swap_left]
    exact U.mul_mem (v _) (U.mul_mem (U.mul_mem t (v _)) (U.inv_mem t))
  apply U.eq_top_iff'.mpr
  intro w
  obtain ⟨a,c,rfl|rfl⟩ := split w
  · exact b _ _
  · exact U.mul_mem (b _ _) t

theorem normalizes {a b : G} (d : base a b ∈ U) :
    a ∈ (U.comap leftCopy).normalizer := by
  refine mem_normalizer_iff.mpr fun g => ?_
  rw [mem_comap,mem_comap,←conjugate_left a b, U.mul_mem_cancel_right (U.inv_mem d),
    U.mul_mem_cancel_left d]

theorem maximal_stabilizer [Nontrivial X] [IsPretransitive G X] (x : X)
    (m : IsCoatom (stabilizer G x)) (h : (stabilizer G x).normalizer = stabilizer G x) :
    IsPreprimitive (W G) (X × X) := by
  haveI := transitive (G := G) (X := X)
  apply (isCoatom_stabilizer_iff_preprimitive (W G) (x,x)).mp
  constructor
  · intro eq
    apply m.ne_top
    apply (stabilizer G x).eq_top_iff'.mpr
    intro a
    have d := mem_stabilizer_iff.mp (eq.ge (mem_top (base a 1)))
    rw [base_action] at d
    exact congrArg Prod.fst d
  intro U k
  have t : turn G ∈ U := k.le (mem_stabilizer_iff.mpr (turn_action _ _))
  have y : stabilizer G x ≤ U.comap leftCopy := by
    intro a v
    apply k.le
    change base a 1 ∈ _
    rw [mem_stabilizer_iff,base_action,mem_stabilizer_iff.mp v,one_smul]
  rcases y.eq_or_lt with p|p
  · have first {a b : G} (v : base a b ∈ U) : a • x = x := by
      have z := normalizes v
      rw [←p,h] at z
      exact z
    have both {a b : G} (v : base a b ∈ U) : base a b • (x,x) = (x,x) := by
      have s : base b a ∈ U := by
        rw [←swap_base]
        exact U.mul_mem (U.mul_mem t v) (U.inv_mem t)
      rw [base_action,first v,first s]
    apply (k.not_ge _).elim
    intro w v
    obtain ⟨a,b,rfl|rfl⟩ := split w
    · exact both v
    · rw [mem_stabilizer_iff,mul_smul,turn_action]
      exact both ((U.mul_mem_cancel_right t).mp v)
  · exact complete t (m.2 _ p)

theorem self_normalizing [IsSimpleGroup T] {J : Subgroup (MulAut T)} (h : ContainsInner J)
    (na : Nonabelian T) {B : Subgroup J} (m : IsCoatom B)
    (miss : ¬ (inside h).range ≤ B) : B.normalizer = B := by
  rcases (le_normalizer : B ≤ B.normalizer).eq_or_lt with p|p
  · exact p.symm
  have bn := normalizer_eq_top_iff.mp (m.2 _ p)
  have b : B = ⊥ := by_contra fun k => miss (essential h B bn k)
  obtain ⟨x,y,a⟩ := na
  have nz : inside h x ≠ 1 := by
    intro e
    have v := inside_injective h ⟨x,y,a⟩ (e.trans (map_one _).symm)
    exact a (by simp [v])
  have t := m.2 (zpowers (inside h x)) (by
    rw [b]
    exact bot_lt_iff_ne_bot.mpr (mt zpowers_eq_bot.mp nz))
  obtain ⟨i,hi⟩ := (show inside h y ∈ zpowers (inside h x) from t.ge (mem_top _))
  exfalso
  apply a
  apply inside_injective h ⟨x,y,a⟩
  rw [map_mul,map_mul,←hi]
  exact ((Commute.refl _).zpow_right i).eq

end Square

end QIso.Supplement.Primitive
