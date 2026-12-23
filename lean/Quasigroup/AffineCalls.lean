import Quasigroup.FlagInheritance
import Quasigroup.InsideList
import Quasigroup.RecordProcedures

/-! Account for calls to an arbitrary subgroup solver. A successful
run visits every layer. An empty coset can skip the remaining layers. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing.Calls
open Short Glue Schreier Tensor
universe u v w r
variable {G : Type u} [Group G] [Finite G] {M : Type v} [AddCommGroup M]
  [DistribMulAction G M] {A B : G → Prop} {n b : ℕ}

structure Result (A : G → Prop) (n : ℕ) where
  state : State G
  correct : (reply state).Correct A
  small : compressed state
  calls : ℕ
  upper : calls ≤ n
  full : state ≠ none → calls = n

def Result.change (d : Result A n) (h : ∀ g, B g ↔ A g) : Result B n :=
  ⟨d.state,fun g => (h g).trans (d.correct g),d.small,d.calls,d.upper,d.full⟩

def Result.recount (d : Result A n) (h : n = b) : Result A b :=
  ⟨d.state,d.correct,d.small,d.calls,d.upper.trans h.le,fun a => (d.full a).trans h⟩

def initial {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    (S : List G) (gen : groupOf S = ⊤) : Result (fun _ : G => True) 0 where
  state := start (select member S)
  correct g := by
    change True ↔ 1⁻¹*g ∈ groupOf (select member S)
    rw [Short.generates ok,gen]
    exact iff_of_true trivial (Subgroup.mem_top _)
  small := trim ok _
  calls := 0
  upper := le_rfl
  full _ := rfl

abbrev Solver (G : Type u) [Group G] [Finite G] (V : Type w)
    [AddCommGroup V] [DistribMulAction G V] :=
  ∀ (S : List G) (P : Patch (groupOf S) V) (v : V),
    {o : State (groupOf S) // (reply o).Correct (fun g => P.error g = v) ∧ compressed o}

def byFlag {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    (h : Stages G b (⊥ : AddSubgroup M) ⊤ n) : Solver G M := by
  intro S P v
  let m := fun x : groupOf S => fun U => member x.val (List.map (groupOf S).subtype U)
  have a : ∀ x U, m x U = true ↔ x ∈ groupOf U := Sims.member_subtype ok _
  let program := P.program v (Section.stages_subgroup (groupOf S) h)
  exact ⟨_,program.correct a (internal_all S),
    run_compressed a (a := start (select m (internal S))) (trim a _) _⟩

def restore (u : G) (S : List G) (s : State (groupOf S)) :=
  Records.shift u (Sims.push (groupOf S).subtype s)

omit [Finite G] in
theorem restore_iff (u : G) (S : List G) (s : State (groupOf S)) (g : G) :
    (reply (restore u S s)).denotes g ↔
      ∃ x, (reply s).denotes x ∧ u*x.val = g := by
  rw [restore,Records.shift_eq,Sims.push_iff]
  exact exists_congr fun x => and_congr_right fun _ => (eq_inv_mul_iff_mul_eq)

theorem restore_small (u : G) (S : List G) {s : State (groupOf S)}
    (h : compressed s) : compressed (restore u S s) := by
  match s with
  | none => trivial
  | some (x,T) =>
    change 2^(T.map (groupOf S).subtype).length ≤ Nat.card G
    rw [List.length_map]
    exact (show 2^T.length ≤ Nat.card (groupOf S) from h).trans
      (Nat.card_le_card_of_injective _ Subtype.val_injective)


def Result.once (d : Result A n)
    (solve : ∀ (u : G) (S : List G), (∀ g, A g ↔ u⁻¹*g ∈ groupOf S) →
      {s : State (groupOf S) // (reply s).Correct (fun x => B (u*x.val)) ∧ compressed s}) :
    Result (fun g => A g ∧ B g) (n+1) := by
  match e : d.state with
  | none =>
    refine ⟨none,?_,trivial,d.calls,d.upper.trans (Nat.le_succ _),fun f => (f rfl).elim⟩
    intro g
    have a := d.correct g
    rw [e] at a
    exact ⟨fun h => (a.mp h.1 : False),False.elim⟩
  | some (u,S) =>
    have a (g : G) : A g ↔ u⁻¹*g ∈ groupOf S := by
      have t := d.correct g
      rw [e] at t
      exact t
    let o := solve u S a
    refine ⟨restore u S o.val,?_,restore_small u S o.property.2,
      d.calls+1,Nat.succ_le_succ d.upper,fun _ => congrArg Nat.succ
        (d.full (by rw [e]; exact Option.some_ne_none _))⟩
    intro g
    rw [restore_iff]
    constructor
    · rintro ⟨hg,hb⟩
      let x : groupOf S := ⟨u⁻¹*g,(a g).mp hg⟩
      have b : u*x.val = g := mul_inv_cancel_left u g
      exact ⟨x,(o.property.1 x).mp (show B (u*x.val) by rw [b]; exact hb),b⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨(a _).mpr (by rw [inv_mul_cancel_left]; exact x.property),
      (o.property.1 x).mpr hx⟩

end QIso.Gluing.Calls
