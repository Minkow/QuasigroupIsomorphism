import Quasigroup.HyperbolicSix

/-! A word of length n uses at most 2n directions. A pair perpendicular to them may be deleted from every factor simultaneously. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}

theorem support (s : Shape K) (S : List (V I K)) (L : List (Aut I K))
    (h : ∀ r ∈ L, r ∈ roots s S) :
    ∃ T : List (V I K), T.length ≤ 2*L.length ∧
      ∀ x y, Free s T x → Free s T y → L.prod ∈ group s (x::y::S) := by
  induction L with
  | nil => exact ⟨[],le_rfl,fun _ _ _ _ => (group s _).one_mem⟩
  | cons g L ih =>
    obtain ⟨T,sz,hT⟩ := ih fun r e => h r (List.mem_cons_of_mem _ e)
    obtain ⟨u,v,a,b,t,rfl⟩ := h _ List.mem_cons_self
    refine ⟨u::v::T,by simp only [List.length_cons]; omega,?_⟩
    intro x y hx hy
    obtain ⟨xu,hx⟩ := hx.of_cons
    obtain ⟨xv,hx⟩ := hx.of_cons
    obtain ⟨yu,hy⟩ := hy.of_cons
    obtain ⟨yv,hy⟩ := hy.of_cons
    rw [List.prod_cons]
    exact (group s _).mul_mem
      (t.mem ((a.cons (symm yu)).cons (symm xu)) ((b.cons (symm yv)).cons (symm xv)))
      (hT x y hx hy)

theorem Short.supported {n : ℕ} (w : Short (roots s S) n g) :
    ∃ T : List (V I K), T.length ≤ 2*n ∧
      ∀ x y, Free s T x → Free s T y → g ∈ group s (x::y::S) := by
  obtain ⟨L,h,t,rfl⟩ := w
  obtain ⟨T,e,v⟩ := support s S L h
  exact ⟨T,by omega,v⟩

end QIso.Hyperbolic

