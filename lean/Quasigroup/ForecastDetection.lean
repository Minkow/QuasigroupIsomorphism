import Quasigroup.ForecastSamples

/-! An overload in either observation is detected before computing any slope. Compare integer powers first and search for a short independent tuple only on a passing set. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Forecast
open Finset Filter Fourier
open Cluster.Paper Numbering.Paper
universe u v w s t i j
variable {T d r k g u q m l e N : ℕ}
variable {η : ℝ}
variable {W x c b : ℕ}
open Energy
variable {A : Type s} {B : Type t} {X : Type u} {Y : Type v}
  {J : Type w} (H : Finset J)

variable [AddCommGroup A] [AddCommGroup X] [Fintype X]
  {p : ℕ} [Fact p.Prime] [Module (ZMod p) X] (R : A → Finset X)

omit [Fintype X] in
theorem id_high {S : Finset X} (j : Unit)
    (a : (S.image (unit X j)).card^T < 2^d)
    (b : 4*W*(l+1) < Module.finrank (ZMod p) (Cluster.slot (unit X) p S j)) :
    High p T d W l S := by
  have e : (unit X j : X → X) = id := rfl
  rw [e,image_id] at a
  rw [Cluster.slot,e,Set.image_id] at b
  exact ⟨a,b⟩

omit [Fintype X] in
theorem read_high (b : Cluster.Overload (unit X) R T W d p) :
    ∃ (q : Form) (x : Labels T d q A), High p T d W (price T d q) (readout p R T d q x) := by
  rcases b with ⟨x,y,j,e,v⟩|⟨x,j,e,v⟩
  · exact ⟨.box,(x,y),id_high j e v⟩
  refine ⟨.grid,x,?_⟩
  rw [grid_price]
  exact id_high j e v

omit [Fintype X] in
theorem enough_points {S : Finset X} {m : ℕ} [DecidableEq X] (x : (tuples p S m).Nonempty) :
    m ≤ Module.finrank (ZMod p) (Submodule.span (ZMod p) (S : Set X)) := by
  obtain ⟨x,v⟩ := x
  obtain ⟨a,lin⟩ := tuple.mp v
  have incl : Set.range x ⊆ (S : Set X) := by
    rintro _ ⟨i,rfl⟩
    exact a i
  have h := Submodule.finrank_mono (Submodule.span_mono (R := ZMod p) incl)
  rw [finrank_span_eq_card lin,Fintype.card_fin] at h
  exact h

omit [Fintype X] in
theorem detect_high {S : Finset X} [DecidableEq X] :
    High p T d W l S ↔ S.card^T < 2^d ∧ (tuples p S (4*W*(l+1)+1)).Nonempty :=
  and_congr_right fun _ => ⟨found, enough_points⟩

end QIso.Forecast

