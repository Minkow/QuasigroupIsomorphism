import Quasigroup.SignedPanelGenerate

/-! Choose three pairwise disjoint ordered pairs. The six omitted indices leave a perfect group as soon as the rank is at least nine. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SignedPanel
open Parabolic Parabolic.Side Detection Moving Signed CentralOrbit
universe u v w
variable {K : Type u} [Field K] {I : Type v} [Fintype I] [DecidableEq I]
    {s : Shape K} {i j k l : I} {d e : Side} {G : Type w} [Group G] [DistribMulAction G (V I K)]
    {F : Component s I G} {form : Bool} {J : Set I}
    (h : HasRoots F form Set.univ) (E : Reserve Set.univ J i j)
set_option maxHeartbeats 640000

abbrev Locations := Fin 3 × Fin 2
variable (A : Locations ↪ I)

def remaining (A : Locations ↪ I) := (Set.range A)ᶜ

omit [DecidableEq I] [Fintype I] in
theorem reserve (t : Fin 3) : Reserve Set.univ (remaining A) (A (t,0)) (A (t,1)) :=
  ⟨Set.subset_univ _,trivial,trivial,
    fun e => (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd (A.injective e)),
    fun h => h ⟨_,rfl⟩,fun h => h ⟨_,rfl⟩⟩

omit [DecidableEq I] [Fintype I] in
theorem elsewhere {t u : Fin 3} (e : t ≠ u) (b : Fin 2) :
    A (u,b) ∉ block (remaining A) (A (t,0)) (A (t,1)) := by
  rintro (m|m|m)
  · exact m ⟨_,rfl⟩
  · exact e (congrArg Prod.fst (A.injective m.symm))
  exact e (congrArg Prod.fst (A.injective (Set.mem_singleton_iff.mp m).symm))

omit [DecidableEq I] in
theorem room (big : 9 ≤ Fintype.card I) : 2 < (remaining A).ncard := by
  have q := Set.ncard_add_ncard_compl (Set.range A)
  rw [Set.ncard_range_of_injective A.injective,Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at q
  unfold remaining
  omega

end QIso.SignedPanel

