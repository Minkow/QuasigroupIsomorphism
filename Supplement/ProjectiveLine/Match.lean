import Supplement.ProjectiveLine.Shears

/-!
# Recognizing the points of a projective line

The line stabilizer has a normal p-subgroup with more than two
elements. Conversely a local subgroup fixes a proper nonzero
subspace, necessarily a line. Equal indices give equal stabilizers.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.ProjectiveLine
open Module Submodule Recognition Realization Isometry
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]

variable [Finite K] [Finite V] (dim : finrank K V = 2) (large : 3 < Nat.card K)
  (p : ℕ) [Fact p.Prime] [CharP K p]
include dim large p

theorem translations (X : OrdinaryPoint K V) : Nat.card K ≤ Nat.card (lineGroup X) := by
  letI := Implementer.finiteLinear K V
  obtain ⟨y,n⟩ := outside (U := X.line) (by rw [line_size,dim]; decide)
  obtain ⟨f,l,u⟩ := functional n
  have build (c : K) : ∃ g : lineGroup X, g.val.val y = y+c • X.vec := by
    have t : f (c • X.vec) = 0 := l _ (X.line.smul_mem c X.mem)
    have k : shear (c • X.vec) f t ∈ Special K V := by
      rw [Recognition.Special,special_derived_of (Or.inr large)]
      exact det_shear p _ _ _
    let g : Special K V := ⟨_,k⟩
    have act (v : V) : g.val v = v + f v • (c • X.vec) := rfl
    have m : g ∈ lineGroup X := by
      refine ⟨fun _ _ => trivial,?_,?_⟩
      · intro w _
        rw [act,add_sub_cancel_left]
        exact X.line.smul_mem _ (X.line.smul_mem c X.mem)
      intro w h
      rw [act,l _ h,zero_smul,add_zero,sub_self]
      exact Submodule.zero_mem _
    exact ⟨⟨g,m⟩,show g.val y = _ by rw [act,u,one_smul]⟩
  choose j e using build
  apply Nat.card_le_card_of_injective j
  intro a b z
  apply smul_left_injective K X.nz
  exact add_left_cancel (show y+a • X.vec = y+b • X.vec by rw [←e,←e,z])

theorem match_points {G : Type v} [Group G] [Finite G] (A B : Cover (Special K V) G) :
    ∃ e : OrdinaryPoint K V ≃ OrdinaryPoint K V, Matches (ordinaryAction A) (ordinaryAction B) e := by
  letI := Implementer.finiteLinear K V
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank K V)
  obtain ⟨x,n⟩ := exists_ne (0 : V)
  let Y : OrdinaryPoint K V := Point.ofVec K n trivial
  let H := stab (ordinaryAction B) Y
  have l : Local p H := B.flag_local _ Y p le_top (fun _ _ _ _ => trivial)
    (lt_of_lt_of_le (by omega : 2 < Nat.card K) (translations dim large p Y))
  obtain ⟨U,n,m,t⟩ := local_subspace (l.lift A.π A.onto A.central)
  have pos : 0 < finrank K U := Nat.pos_of_ne_zero (mt (Submodule.finrank_eq_zero.mp) n)
  have d : finrank K U = 1 := by
    have a := U.finrank_le
    have s : finrank K U ≠ finrank K V := mt Submodule.eq_top_of_finrank_eq m
    omega
  obtain ⟨X,h⟩ := rank_one_point d
  have u := ordinary_transitive p A (Or.inr large)
  have v := ordinary_transitive p B (Or.inr large)
  apply match_of_stab u v X Y
  symm
  exact index_rigid (A.fixed_of_preserves _ (by rwa [h])) (by rw [u.index X,v.index Y])

end QIso.Supplement.ProjectiveLine
