import Quasigroup.CatalogTrials

/-! A bit budget measures every tentative assignment, including repeated and unsuccessful ones. Completeness is required separately for each admissible move. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Catalog
open Finset
universe s t u v w i j a b c
variable {Ω : Type u} {J : Type v} {A : Type w} {B : Type i} {I : Type j}
    {D : J → Ω → Prop} {eval : Ω → A → B} {n m k r : ℕ}
variable {Y : Type b} {X : Type a} {V : I → Type c}

def Runs (R : Ω → Prop) (k : ℕ) (P : Trials.{s} X) (ok : Ω → X → Prop) :=
  P.count ≤ 2^k ∧ ∀ e, R e → ∃ i, ok e (P.value i)

variable {R : Ω → Prop} {P : Trials.{s} X} {Q : Trials.{s} Y}
    {ok : Ω → X → Prop} {test : Ω → Y → Prop}

theorem Runs.weaken (h : Runs R k P ok) (a : k ≤ r) : Runs R r P ok :=
  ⟨h.1.trans (Nat.pow_le_pow_right (by decide) a),h.2⟩

theorem Runs.change (h : Runs R k P ok) (f : X → Y)
    (a : ∀ e, R e → ∀ x, ok e x → test e (f x)) :
    Runs R k (P.change f) test := by
  refine ⟨h.1,fun e m => ?_⟩
  obtain ⟨i,v⟩ := h.2 e m
  exact ⟨i,a e m _ v⟩

theorem Runs.zip (h : Runs R k P ok) (v : Runs R r Q test) :
    Runs R (k+r) (P.zip Q) (fun e y => ok e y.1 ∧ test e y.2) := by
  refine ⟨?_,fun e m => ?_⟩
  · rw [Trials.zip_count,pow_add]
    exact Nat.mul_le_mul h.1 v.1
  obtain ⟨i,t⟩ := h.2 e m
  obtain ⟨j,u⟩ := v.2 e m
  exact ⟨(i,j),t,u⟩

theorem run_all [Fintype I] {L : ∀ i, Trials.{s} (V i)}
    {f : ∀ i, Ω → V i → Prop} (h : ∀ i, Runs R k (L i) (f i)) :
    Runs R (k*Fintype.card I) (Trials.all L) (fun e y => ∀ i, f i e (y i)) := by
  refine ⟨Trials.cost L (fun i => (h i).1),fun e m => ?_⟩
  choose v u using fun i => (h i).2 e m
  exact ⟨v,u⟩

end QIso.Catalog

