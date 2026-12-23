import Quasigroup.WindowRunProgram

/-! The assumptions identify codes and finite arithmetic. They do not posit a subspace list, minimizer or oracle for comparing real entropies. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace QIso.WindowRun
open Finset
universe u v
variable {Ω : Type v} {G : Type u} {p r : ℕ}
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 17200
set_option synthInstance.maxHeartbeats 295000
open Entropy Entropy.Window
variable [Fintype Ω] [Nonempty Ω] [AddCommGroup G] [DecidableEq G] [NeZero p]
  {W : Window G} {X : Ω → G} {T : Input Ω G p r}
  {hP : ∀ x : G, p • x = 0}
  {C D E : Finset G}

structure Models (T : Input Ω G p r) (W : Window G) (X : Ω → G)
    (hP : ∀ x : G, p • x = 0) : Prop where
  names : ∀ x, x ∈ T.names
  size : T.names.length = Fintype.card Ω
  origin : T.zero = 0
  read : T.view = W.view
  small : ∀ a ∈ T.dictionary, W.size a ≤ r
  complete : ∀ a, W.size a ≤ r → ∃ x ∈ T.dictionary, W.view x = W.view a
  labels : ∀ a b, T.difference a b = W.view (X a-X b)
  shifts : ∀ a v c, T.translate a v c =
    W.view (a + combine hP (directions X v) c)

namespace Models
variable (m : Models T W X hP)
include m

omit [Nonempty Ω] [DecidableEq G] in
theorem covered (v : Request Ω r) : v ∈ T.queries :=
  Numbering.all_words (fun x => List.mem_product.mpr ⟨m.names x.1,m.names x.2⟩) v

omit [Nonempty Ω] [DecidableEq G] in
theorem count : T.queries.length = (Fintype.card Ω * Fintype.card Ω)^r := by
  have a : (T.names.product T.names).length = T.names.length*T.names.length :=
    List.length_product T.names T.names
  rw [Input.queries,Numbering.word_count,a,m.size]

omit [Nonempty Ω] in
theorem short : (↑T.short : Set G) = W.shortValues r := by
  ext a
  simp only [Input.short,m.read,Finset.mem_coe,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨x,h,rfl⟩
    exact ⟨x,m.small x h,rfl⟩
  rintro ⟨x,h,rfl⟩
  exact m.complete x h

omit [Nonempty Ω] in
theorem lookup {a : G} (ha : a ∈ W.shortValues r) :
    W.size (T.lift a) ≤ r ∧ W.view (T.lift a) = a := by
  obtain ⟨x,hx,rfl⟩ := ha
  obtain ⟨y,hy,e⟩ := m.complete x hx
  rw [Input.lift,m.read]
  cases h : T.dictionary.find? (fun z => decide (W.view z = W.view x)) with
  | none => exact (List.find?_eq_none.mp h y hy (decide_eq_true e)).elim
  | some b =>
    have z := List.find?_some h
    exact ⟨m.small b (List.mem_of_find?_eq_some h),of_decide_eq_true z⟩

end Models

end QIso.WindowRun

