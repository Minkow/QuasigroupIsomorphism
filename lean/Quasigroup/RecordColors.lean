import Quasigroup.RecordProcedures
import Quasigroup.StateTest

/-! A slow independent reference solver for a bounded color set.
At most two to the number of distinct positions many colorings occur. -/
set_option autoImplicit false
namespace QIso.Records
open Short Schreier Glue
universe u v w
variable {G : Type u} [Group G]
variable {X : Type v} [MulAction G X]

variable [DecidableEq X] (S : List G) (D : List X) (c d : X → Bool)

def preserves (G : Type u) [Group G] [MulAction G X] (D : List X) (c : X → Bool) :
    Subgroup G where
  carrier := {g | Maps D.toFinset D.toFinset g ∧ ∀ x ∈ D, c x = c (g • x)}
  one_mem' := ⟨fun _ => by rw [one_smul],fun _ _ => by rw [one_smul]⟩
  mul_mem' := by
    rintro a b ⟨A,p⟩ ⟨B,q⟩
    refine ⟨fun x => by rw [mul_smul]; exact (B x).trans (A _),?_⟩
    intro x hx
    rw [mul_smul]
    exact (q x hx).trans (p _ (List.mem_toFinset.mp ((B x).mp (List.mem_toFinset.mpr hx))))
  inv_mem' := by
    rintro a ⟨A,p⟩
    have t (x : X) : x ∈ D.toFinset ↔ a⁻¹ • x ∈ D.toFinset := by
      simpa only [smul_inv_smul] using (A (a⁻¹ • x)).symm
    refine ⟨t,fun x hx => ?_⟩
    have m := p (a⁻¹ • x) (List.mem_toFinset.mp ((t x).mp (List.mem_toFinset.mpr hx)))
    simpa only [smul_inv_smul] using m.symm

def tests (g : G) := D.all fun x => decide (g • x ∈ D) && decide (c x = c (g • x))
def moves (g : G) := D.all fun x => decide (c x = d (g • x))

theorem tests_iff (g : G) : tests D c g = true ↔ g ∈ preserves G D c := by
  simp only [tests,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨onto _ _ rfl ?_,fun x hx => (h x hx).2⟩
    exact fun x hx => List.mem_toFinset.mpr (h x (List.mem_toFinset.mp hx)).1
  exact fun h x hx => ⟨List.mem_toFinset.mp ((h.1 x).mp (List.mem_toFinset.mpr hx)),h.2 x hx⟩

variable (invariant : Stable S D)
include invariant

theorem preserves_iff {g : G} (m : g ∈ groupOf S) :
    g ∈ preserves G D c ↔ ∀ x ∈ D, c x = c (g • x) := by
  exact ⟨fun h => h.2,fun h =>
    ⟨onto _ _ rfl (fun x a => List.mem_toFinset.mpr (invariant g m x (List.mem_toFinset.mp a))),h⟩⟩

theorem positions_small : Small (groupOf S) (preserves G D c) (2^D.toFinset.card) := by
  let f := fun (g : G) (x : ↥D.toFinset) => c (g⁻¹ • (x : X))
  have count : Nat.card (↥D.toFinset → Bool) = 2^D.toFinset.card := by
    rw [Nat.card_fun,Nat.card_eq_fintype_card (α := ↥D.toFinset),Fintype.card_coe]
    simp
  refine by_values f count.le ?_
  intro g hg a ha eq
  apply (preserves_iff S D c invariant ((groupOf S).mul_mem ((groupOf S).inv_mem ha) hg)).mpr
  intro x m
  have h : c (g⁻¹ • g • x) = c (a⁻¹ • g • x) :=
    congrFun eq ⟨_,List.mem_toFinset.mpr (invariant g hg x m)⟩
  rwa [inv_smul_smul,←mul_smul] at h

omit invariant in
def compareColors := findState S (tests D c) (moves D c d) (2^D.toFinset.card)

theorem colors_correct :
    (reply (compareColors S D c d)).Correct (Color S D c d) := by
  refine findState_correct _ _ _ _ (tests_iff D c) (fun _ _ => ?_) ?_
    (positions_small S D c invariant)
  · simp only [moves,List.all_eq_true,decide_eq_true_eq]
  intro a ha h g hg
  rw [preserves_iff S D c invariant ((groupOf S).mul_mem ((groupOf S).inv_mem ha) hg)]
  refine forall_congr' fun x => forall_congr' fun m => ?_
  have e := h _ (invariant _ ((groupOf S).mul_mem ((groupOf S).inv_mem ha) hg) x m)
  rw [mul_smul,smul_inv_smul] at e
  rw [mul_smul,e]

end QIso.Records
