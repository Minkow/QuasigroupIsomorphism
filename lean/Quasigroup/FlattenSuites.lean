import Quasigroup.FlattenExact

/-! Bound the actual number of systems, the maximum number of conditions per system and the sum of their lengths. All systems act on the original slots. -/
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
open Catalog Palette Numbering.Paper Restriction Forecast
open scoped Forecast Panel
variable {J : Type i} {d T W : ℕ} {η ζ : ℝ}
    {F : Cell s → Z} (H : Finset J) (g : J → Cell t → Z)
    (e₀ : Move s t) (p : Focus s → ℕ)
    [∀ i, Fact (Nat.Prime (p i))]
    [∀ i, Module (ZMod (p i)) i.axis.V]
    [∀ i, Module (ZMod (p i)) (i.send e₀).axis.V]

abbrev Suite (s t : Shape.{u}) := List (List (Condition (Cell s) (Cell t)))

def Valid (F : Cell s → Z) (T d : ℕ) (L : J → Suite s t) :=
  (∀ j ∈ H, (L j).length ≤ 2^Shared.cost T ∧
    (∀ l ∈ L j, l.length ≤ 2^footprint d) ∧
    ∀ e : Move s t, (∃ l ∈ L j, Meets e.act l) ↔ ∀ x, g j (e.act x) = F x) ∧
  (∑ j ∈ H, (L j).length) ≤ 2^prefixBits T

omit [AddCommGroup X] in
theorem weight (L : List (List X)) (h : ∀ l ∈ L, l.length ≤ n) :
    L.flatten.length ≤ L.length*n := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.flatten_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul,add_comm]
    exact Nat.add_le_add (ih (fun l m => h l (List.mem_cons_of_mem _ m)))
      (h _ List.mem_cons_self)

theorem total {L : J → Suite s t} (h : Valid H g F T d L) :
    (∑ j ∈ H, (L j).flatten.length) ≤ 2^(prefixBits T+footprint d) := by
  refine (sum_le_sum (fun j m => weight _ (h.1 j m).2.1)).trans ?_
  rw [← sum_mul,pow_add]
  exact Nat.mul_le_mul_right _ h.2

def suites (R : Reader Z s t (Formula Z t)) (A : Formula Z s) (r d : ℕ) (j : J) : Suite s t :=
  (answers e₀ p R A r d (g j)).map (list A)

theorem provided {R : Reader Z s t (Formula Z t)} {A : Formula Z s}
    (b : A.cost ≤ 2^footprint d)
    (u : Covers e₀ p R A (H.image g) F r d T)
    (w : (∑ j ∈ H, (attempts e₀ p R r d (g j)).count) ≤ 2^prefixBits T) :
    Valid H g F T d (suites g e₀ p R A r d) := by
  have h (j) : (suites g e₀ p R A r d j).length ≤ (attempts e₀ p R r d (g j)).count := by
    rw [suites,List.length_map]
    exact answers_length _ _ _ _ _
  refine ⟨?_,(sum_le_sum (fun j _ => h j)).trans w⟩
  intro j m
  have y := u _ (mem_image_of_mem g m)
  refine ⟨(h j).trans y.1,?_,fun e => ?_⟩
  · intro l i
    obtain ⟨D,_,rfl⟩ := List.mem_map.mp i
    exact (size _ _).trans b
  rw [← compare_all y.2 e]
  simp [suites]

theorem convert (v : Compiled e₀ p H g F T n d r) :
    ∃ (A : Formula Z s) (R : Reader Z s t (Formula Z t)),
      A.Valid F ∧ Valid H g F T d (suites g e₀ p R A r d) := by
  obtain ⟨A,R,a,_,_,_,b,_,_,u,w⟩ := v
  exact ⟨A,R,a,provided H g e₀ p b u w⟩

end QIso.Flatten

