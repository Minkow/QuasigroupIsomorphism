import Supplement.Grids.Cost
import Supplement.Verification.Conclusion

/-!
# Connecting the array verdict to the entire coset and rejection record

An accepted input stream determines the unique record of the decoded
tables. Its length and charge are separate assertions. The charge bound
also applies to invalid arrays and to streams rejected before their end.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.Grids
open Input Trace Verification AllOrders
variable {n k : ℕ} {A : Type}

abbrev Family (n : ℕ) (X : Type) := Table (Fin n) → Table (Fin n) → X

structure Contract (o : Family n (Output A)) (m : Family n Meter)
    (P : Table (Fin n) → Table (Fin n) → Prop) (b : ℝ) : Prop where
  state : ∀ D E x, (search o D E).1 = some x ↔
    ∃ U V, grid U = D ∧ grid V = E ∧ (o U V).state = x
  malformed : ∀ D E, (search o D E).1 = none ↔ ¬ (Valid n D ∧ Valid n E)
  rejected : ∀ D E, (search o D E).1 = some none ↔
    ∃ U V, grid U = D ∧ grid V = E ∧ P U V
  verdict : ∀ D E s, (inspect m D E s).1 = onGrids (fun U V => (o U V).reader) D E s
  accepts : ∀ D E s, (inspect m D E s).1 = some true ↔
    ∃ U V, grid U = D ∧ grid V = E ∧ s = (o U V).data ∧ P U V
  complete : ∀ D E, (∃ s, (inspect m D E s).1 = some true) ↔ (search o D E).1 = some none
  length : ∀ D E s, (inspect m D E s).1 = some true → (s.length : ℝ) ≤ b
  search_bound : ∀ D E, ((search o D E).2 : ℝ) ≤ 21*b
  reader_bound : ∀ D E, ∃ B : ℕ, (B : ℝ) ≤ 22*b ∧ ∀ s,
    (inspect m D E s).2 ≤ B ∧ ((inspect m D E s).1 = some true → (inspect m D E s).2 = B)

variable {o : Family n (Output A)} {m : Family n Meter}
  {P : Table (Fin n) → Table (Fin n) → Prop} {b : ℝ}

theorem Contract.no_verdict (h : Contract o m P b) (D E : Grid) (s : Bits) :
    (inspect m D E s).1 = none ↔ ¬ (Valid n D ∧ Valid n E) := by
  rw [h.verdict,Trace.malformed]

theorem Contract.unique (h : Contract o m P b) {D E : Grid} {s t : Bits}
    (u : (inspect m D E s).1 = some true) (v : (inspect m D E t).1 = some true) : s = t := by
  obtain ⟨U,V,rfl,rfl,rfl,_⟩ := (h.accepts _ _ _).mp u
  obtain ⟨X,Y,hx,hy,rfl,_⟩ := (h.accepts _ _ _).mp v
  have x := (decode_iff.mpr hx).symm.trans (decode_grid U)
  have y := (decode_iff.mpr hy).symm.trans (decode_grid V)
  rw [Option.some.inj x,Option.some.inj y]

variable {cut : Cut k}
  (checks : ∀ U V, Counted (m U V) (o U V) (P U V) (cut.bound n))
include checks

theorem agreement (D E : Grid) (s : Bits) :
    (inspect m D E s).1 = onGrids (fun U V => (o U V).reader) D E s := by
  by_cases h : Valid n D ∧ Valid n E
  · obtain ⟨_,_,t⟩ := checks (make D h.1) (make E h.2)
    rw [inspect,valid _ h,onGrids,decode,dif_pos h.1,decode,dif_pos h.2]
    exact congrArg some (t s).1
  rw [inspect,invalid _ h,(Trace.malformed _ _ _ _).mpr h]

theorem inspect_bound (hn : 0 < n) (D E : Grid) :
    ∃ B : ℕ, (B : ℝ) ≤ 22*cut.bound n ∧ ∀ s,
      (inspect m D E s).2 ≤ B ∧ ((inspect m D E s).1 = some true → (inspect m D E s).2 = B) := by
  have g := grids_le cut hn
  by_cases h : Valid n D ∧ Valid n E
  · obtain ⟨B,u,t⟩ := checks (make D h.1) (make E h.2)
    refine ⟨2*cost n+B,by rw [Nat.cast_add]; linarith,fun s => ?_⟩
    rw [inspect,valid _ h]
    exact ⟨Nat.add_le_add_left (t s).2.2.1 _,fun a =>
      congrArg (2*cost n+·) ((t s).2.2.2 (Option.some.inj a))⟩
  have e : (((pair n D E).spent) : ℝ) ≤ 20*cut.bound n :=
    (Nat.cast_le.mpr (pair_spec D E).limit).trans g
  refine ⟨(pair n D E).spent,by linarith [Nat.cast_nonneg (α := ℝ) (pair n D E).spent],?_⟩
  intro s
  rw [inspect,invalid _ h]
  exact ⟨le_rfl,fun _ => rfl⟩

theorem contract (hn : 0 < n)
    (negative : ∀ U V, (o U V).state = none ↔ P U V)
    (records : Checked (fun U V => (o U V).reader) (fun U V => (o U V).data) P (cut.bound n))
    (pay : ∀ U V, ((o U V).count : ℝ) ≤ cut.bound n) :
    Contract o m P (cut.bound n) := by
  have reject (D E : Grid) : (search o D E).1 = some none ↔
      ∃ U V, grid U = D ∧ grid V = E ∧ P U V := by
    rw [search,some_iff]
    exact exists_congr fun U => exists_congr fun V =>
      and_congr Iff.rfl (and_congr Iff.rfl (negative U V))
  refine ⟨fun _ _ _ => some_iff _ _,fun _ _ => none_iff _,reject,agreement checks,?_,?_,?_,?_,
    inspect_bound checks hn⟩
  · intro D E s
    rw [agreement checks,records.accept]
  · intro D E
    rw [reject,←records.complete]
    exact exists_congr fun s => by rw [agreement checks]
  · intro D E s a
    rw [agreement checks] at a
    exact (records.sound a).1
  intro D E
  have t := grids_le cut hn
  have p : 0 ≤ cut.bound n := by unfold Cut.bound; positivity
  exact (bound (fun U V => ((o U V).state,(o U V).count)) pay p D E).trans (by linarith)

end QIso.Supplement.Grids
