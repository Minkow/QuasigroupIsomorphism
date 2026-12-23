import Quasigroup.HyperbolicStage

/-! Convert arbitrary forbidden directions into a short list of pure hyperbolic pairs. This includes repeated directions and zero tests. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}

theorem Stage.include_both (E : Stage s S) (big : 2*(S.length+2+28) < Fintype.card I)
    (x : V I K) :
    ∃ T, Stage s T ∧ T.length ≤ S.length+4 ∧
      ∀ z, Free s T z → Free s S z ∧ s.form z x = 0 := by
  obtain ⟨A,h,n,u⟩ := E.include_one (by omega) (show Pure (high x.1) from Or.inl rfl)
  obtain ⟨B,j,m,v⟩ := h.include_one (by omega) (show Pure (low x.2) from Or.inr rfl)
  refine ⟨B,j,by omega,?_⟩
  intro z e
  obtain ⟨t,l⟩ := v z e
  obtain ⟨k,f⟩ := u z t
  refine ⟨k,?_⟩
  have a := s.add_form z (high x.1) (low x.2)
  rwa [parts,f,l,add_zero] at a

theorem Stage.include_all (E : Stage s S) (L : List (V I K))
    (big : 2*(S.length+4*L.length+28) < Fintype.card I) :
    ∃ T, Stage s T ∧ T.length ≤ S.length+4*L.length ∧
      ∀ z, Free s T z → Free s S z ∧ Free s L z := by
  induction L generalizing S with
  | nil => exact ⟨S,E,by simp,fun _ t => ⟨t,by simp [Free]⟩⟩
  | cons x L ih =>
    rw [List.length_cons] at big
    obtain ⟨A,h,n,u⟩ := E.include_both (by omega) x
    obtain ⟨B,j,m,v⟩ := ih h (by omega)
    refine ⟨B,j,by rw [List.length_cons]; omega,?_⟩
    intro z e
    obtain ⟨t,l⟩ := v z e
    obtain ⟨k,f⟩ := u z t
    exact ⟨k,l.cons f⟩

theorem complete (s : Shape K) (L : List (V I K))
    (big : 2*(4*L.length+28) < Fintype.card I) :
    ∃ T, Stage s T ∧ T.length ≤ 4*L.length ∧ ∀ z, Free s T z → Free s L z := by
  obtain ⟨T,e,n,f⟩ := (Stage.nil (s := s)).include_all L (by simpa using big)
  exact ⟨T,e,by simpa using n,fun _ t => (f _ t).2⟩

end QIso.Hyperbolic

