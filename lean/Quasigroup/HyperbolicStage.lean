import Quasigroup.HyperbolicConstraint

/-! Record the pointwise stabilizer after each deletion. A redundant test consumes no pair. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}

structure Stage (s : Shape K) (S : List (V I K)) : Prop where
  split : Split s S
  project : Projects s S
  trim : group s [] ⊓ fixed S ≤ group s S

theorem Stage.nil : Stage s ([] : List (V I K)) := ⟨.empty,.empty,inf_le_left⟩

theorem Stage.step {a b : I → K} (E : Stage s S)
    (big : 2*(S.length+28) < Fintype.card I)
    (t : Pair s (high a) (low b)) (m : Free s S (high a)) (n : Free s S (low b)) :
    Stage s (high a::low b::S) := by
  refine ⟨E.split.cons _ _,E.project.cons t m n,?_⟩
  intro g h
  have f := fixed_iff.mp h.2
  rw [← delete_pair t m n big]
  exact ⟨E.trim ⟨h.1,fixed_iff.mpr (fun z l => f z (by simp [l]))⟩,
    two_iff.mpr ⟨f _ (by simp),f _ (by simp)⟩⟩

theorem Stage.include_one (E : Stage s S) (big : 2*(S.length+28) < Fintype.card I)
    (t : Pure x) :
    ∃ T, Stage s T ∧ T.length ≤ S.length+2 ∧
      ∀ z, Free s T z → Free s S z ∧ s.form z x = 0 := by
  by_cases h : ∀ z, Free s S z → s.form z x = 0
  · exact ⟨S,E,by omega,fun z m => ⟨m,h z m⟩⟩
  push Not at h
  obtain ⟨z,f,r⟩ := h
  obtain ⟨a,b,m,n,u,d⟩ := extra E.split E.project t f r
  let c := (s.form (high a) (low b))⁻¹
  have p : Pair s (high (c • a)) (low b) := by
    refine ⟨null_high _ _,null_low _ _,?_⟩
    rw [high_smul,scale]
    exact inv_mul_cancel₀ u
  have ma : Free s S (high (c • a)) := by rw [high_smul]; exact m.smul c
  refine ⟨_,E.step big p ma n,by simp,?_⟩
  intro w h
  obtain ⟨e,v⟩ := h.of_cons
  rw [high_smul,scale'] at e
  have l : s.form w (high a) = 0 :=
    (mul_eq_zero.mp e).resolve_left ((map_ne_zero s.σ).mpr (inv_ne_zero u))
  exact ⟨v.of_cons.2,d _ (v.cons l)⟩

end QIso.Hyperbolic

