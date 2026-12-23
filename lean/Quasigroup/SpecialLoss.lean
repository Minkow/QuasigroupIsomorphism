import Quasigroup.SpecialPair
import Quasigroup.SpecialQuasi

/-! A genuine central loss with two surjective quasisimple rows in a finite perfect group. No claim about two *natural classical* rows follows from this example. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Special
open Subgroup Moving Separation
universe u
variable {G : Type u} [Group G]

theorem loss (G : Type u) [Group G] :
    (Cut.sample (pair G) {true}).ker = center G := by
  refine Eq.trans ?_ (QuotientGroup.ker_mk' (center G))
  ext g
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
  constructor
  · exact fun h => congrFun h ⟨true,by simp⟩
  intro h
  funext b
  obtain ⟨b,hb⟩ := b
  obtain rfl := Finset.mem_singleton.mp hb
  exact h

structure Example (G : Type u) [Group G] : Prop where
  finite : Finite G
  perfect : Perfect (⊤ : Subgroup G)
  groups : ∀ i, Quasi (RowGroup G i)
  onto : ∀ i, Function.Surjective (pair G i)
  joint : ∀ x y, (∀ i, pair G i x = pair G i y) → x = y
  selected : Cut.Choice (pair G) {true}
  full : Function.Surjective (Cut.sample (pair G) {true})
  lost : ¬Function.Injective (Cut.sample (pair G) {true})

theorem failure [Finite G] (q : Quasi G) {z : G} (hz : z ∈ center G) (ne : z ≠ 1) :
    Example G := by
  refine ⟨inferInstance,q.perfect,both_quasi q,onto G,faith,representatives q,
    Cut.Choice.full (fun i => .inr (both_quasi q i)) (onto G) (representatives q),?_⟩
  intro inj
  have e : z ∈ (Cut.sample (pair G) {true}).ker := by rwa [loss]
  exact ne (inj ((MonoidHom.mem_ker.mp e).trans (map_one _).symm))

open Matrix

theorem even_rank {I : Type u} [Fintype I] [DecidableEq I]
    [Fact (Even (Fintype.card I))] (big : 5 ≤ Fintype.card I) (i : I)
    {K : Type u} [Field K] [Finite K] (h : (-1 : K) ≠ 1) :
    Example (SpecialLinearGroup I K) :=
  failure (quasi big K) (central_sign (I := I) K) (sign_ne_one i h)

theorem six_by_six : Example (SpecialLinearGroup (Fin 6) (ZMod 3)) := by
  letI : Fact (Even (Fintype.card (Fin 6))) := ⟨by rw [Fintype.card_fin]; exact ⟨3,rfl⟩⟩
  have h : (-1 : ZMod 3) ≠ 1 := by decide
  exact even_rank (K := ZMod 3) (by simp) (0 : Fin 6) h

end QIso.Special

