import Quasigroup.HyperbolicWindow
import Quasigroup.HyperbolicHalves

/-! A fresh pure hyperbolic pair inside any block of more than twice the number of forbidden directions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic Matrix Module Submodule LinearMap
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {J : Type w} [Fintype J] {L : Type z} [Fintype L]

theorem window (s : Shape K) (S : List (V I K)) (e : J ↪ I)
    (big : 2*S.length < Fintype.card J) :
    ∃ x y : I → K, Pair s (high x) (low y) ∧ Free s S (high x) ∧ Free s S (low y) ∧
      ∀ i ∉ Set.range e, x i = 0 ∧ y i = 0 := by
  let p (j : Fin S.length) := bar s (S.get j).2 ∘ e
  let q (j : Fin S.length) := (S.get j).1 ∘ e
  obtain ⟨x,y,h,u,v⟩ := fit p q (by rwa [Fintype.card_fin])
  refine ⟨put e x,bar s (put e y),⟨null_high _ _,null_low _ _,?_⟩,?_,?_,?_⟩
  · rw [low_right,twice]
    change put e x ⬝ᵥ put e y = 1
    rw [put_dot,show put e y ∘ e = y from funext (put_at _ _),h]
  · intro z m
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp m
    rw [high_left,put_dot,dotProduct_comm]
    exact u j
  · intro z m
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp m
    apply symm
    rw [low_right,twice,dotProduct_comm,put_dot,dotProduct_comm]
    exact v j
  intro i m
  exact ⟨put_away _ _ m,by rw [bar,Function.comp_apply,put_away e y m,map_zero]⟩

theorem spare (s : Shape K) (S : List (V I K)) (big : 2*S.length < Fintype.card I) :
    ∃ x y : I → K, Pair s (high x) (low y) ∧ Free s S (high x) ∧ Free s S (low y) := by
  obtain ⟨x,y,h,t,u,_⟩ := window s S (Function.Embedding.refl I) big
  exact ⟨x,y,h,t,u⟩

theorem fresh (s : Shape K) (S : List (V I K)) (big : 2*S.length < Fintype.card I) :
    ∃ x y, Pair s x y ∧ Free s S x ∧ Free s S y := by
  obtain ⟨x,y,h,t,u⟩ := spare s S big
  exact ⟨_,_,h,t,u⟩

end QIso.Hyperbolic

