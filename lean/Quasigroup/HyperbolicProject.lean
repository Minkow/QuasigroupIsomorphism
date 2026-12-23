import Quasigroup.HyperbolicDelete

/-! Two invariants of the removed pairs. They preserve separation into halves and allow a representative of every restricted functional. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}

theorem on_high (s : Shape K) (x : I → K) (z : V I K) :
    s.form z (high x) = s.form (low z.2) (high x) := by
  rw [flip s (high x),flip s (high x) (low z.2),high_left,high_left]
  rfl

theorem on_low (s : Shape K) (x : I → K) (z : V I K) :
    s.form z (low x) = s.form (high z.1) (low x) := by rw [low_right,low_right]; rfl

def Split (s : Shape K) (S : List (V I K)) : Prop :=
  ∀ z, Free s S z → Free s S (high z.1) ∧ Free s S (low z.2)

def Projects (s : Shape K) (S : List (V I K)) : Prop :=
  ∀ x, ∃ y, Free s S y ∧ ∀ z, Free s S z → s.form z y = s.form z x

theorem Split.empty : Split s ([] : List (V I K)) := by simp [Split,Free]

theorem Projects.empty : Projects s ([] : List (V I K)) :=
  fun x => ⟨x,by simp [Free],fun _ _ => rfl⟩

theorem Split.cons (e : Split s S) (a b : I → K) : Split s (high a::low b::S) := by
  intro z h
  obtain ⟨p,h⟩ := h.of_cons
  obtain ⟨q,h⟩ := h.of_cons
  obtain ⟨i,j⟩ := e z h
  rw [on_high] at p
  rw [on_low] at q
  exact ⟨(i.cons q).cons (high_high _ _ _),(j.cons (low_low _ _ _)).cons p⟩

theorem Projects.cons (e : Projects s S) (p : Pair s a b) (ha : Free s S a)
    (hb : Free s S b) : Projects s (a::b::S) := by
  intro x
  obtain ⟨y,t,r⟩ := e x
  let c := s.form y b
  let d := s.form y a / (-s.η)
  let w := y - c • a - d • b
  have f : Free s S w := (t.sub (ha.smul c)).sub (hb.smul d)
  have u : s.form w b = 0 := by
    rw [show w = y - c • a - d • b from rfl,sub,sub,scale,scale,p.snd.polar,p.unit,
      mul_zero,mul_one,sub_zero]
    exact sub_self _
  have v : s.form w a = 0 := by
    unfold w d
    rw [sub,sub,scale,scale,p.fst.polar,p.back,mul_zero,sub_zero,
      div_mul_cancel₀ _ (neg_ne_zero.mpr s.eta_ne),sub_self]
  refine ⟨w,(f.cons u).cons v,?_⟩
  intro z m
  obtain ⟨i,m⟩ := m.of_cons
  obtain ⟨j,m⟩ := m.of_cons
  unfold w
  rw [sub',sub',scale',scale',i,j,mul_zero,mul_zero,sub_zero,sub_zero,r z m]

end QIso.Hyperbolic

