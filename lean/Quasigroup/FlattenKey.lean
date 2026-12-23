import Quasigroup.FlattenRigid

/-! Compare every dictionary entry, even at unused addresses. Phase equality is required after applying the inverse change of variables. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Flatten
open Plot Finset Fourier.Predictor
universe u v w a b c i j
variable {s t s' t' : Shape.{u}} {B C : Block.{u}} {Z : Type v}
  {X : Type a} {Y : Type b} {U : Type c} {V : Type w}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup U] [AddCommGroup V]
  {m n k r : ℕ}

theorem meet_vector (e : X ≃+ Y) (c : Fin k → Condition X Y) :
    Meets e (List.ofFn c) ↔ ∀ i, Holds e (c i) := by
  constructor
  · exact fun h i => h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  intro h q m
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
  exact h i

theorem match_vector (e : X ≃+ Y) (q : Fin k → X → ZMod n) (u : Fin k → Y → ZMod n) :
    (∀ i x, q i x = u i (e x)) ↔ (fun i y => q i (e.symm y)) = u :=
  ⟨fun h => funext (fun i => (match_at _ _ _).mp (h i)),
    fun h i => (match_at e _ _).mpr (congrFun h i)⟩

theorem key_exact (e : Move s t) (A : Key s Z) (D : Key t Z) :
    Meets e.act (keyList A D) ↔ A.push e = D := by
  obtain ⟨m,p,k,q,a,L⟩ := A
  obtain ⟨n,c,r,u,b,M⟩ := D
  by_cases h : m = n
  · subst n
    by_cases j : k = r
    · subst r
      simp [keyList,meet_append,meet_guard,meet_vector,Holds,Key.push]
      exact and_comm.trans (and_congr_left fun _ => match_vector e.act q u)
    simp [keyList,j,meet_one,Holds,Key.push]
  simp [keyList,h,meet_one,Holds,Key.push]

end QIso.Flatten

