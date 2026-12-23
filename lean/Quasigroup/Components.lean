import Quasigroup.Consistency
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.GroupAction.Basic

/-! Legal choices in distinct components can be patched independently.
No assertion is made that all choices at a root are legal. A cycle
can cut down its root projection to a proper subset. -/
noncomputable section
set_option autoImplicit false
open Relation
open scoped Classical
namespace QIso.Consistency
universe u v
variable {I : Type u} {C : I → Type v} {R : Pairs C}

abbrev Solution (R : Pairs C) := {s : ∀ i, C i // Satisfies R s}

namespace Network
variable (N : Network R)
abbrev Part := Quotient N.connected
def part (i : I) : N.Part := Quotient.mk N.connected i
abbrev Options (q : N.Part) := Set.range (fun s : Solution R => s.val q.out)

theorem out (q : N.Part) : N.part q.out = q := Quotient.out_eq _

theorem agree (s t : Solution R) {i j : I} (h : N.part i = N.part j)
    (he : s.val i = t.val i) : s.val j = t.val j := by
  have p : ReflTransGen N.edge i j := Quotient.exact h
  clear h
  induction p with
  | refl => exact he
  | @tail a b _ e ih =>
    exact N.determined a b e _ _ _ (s.property a b) (ih.symm ▸ t.property a b)

theorem agree_iff (s t : Solution R) {i j : I} (h : N.part i = N.part j) :
    s.val i = t.val i ↔ s.val j = t.val j :=
  ⟨N.agree s t h,N.agree s t h.symm⟩

def patch (s : N.Part → Solution R) : Solution R :=
  ⟨fun i => (s (N.part i)).val i,by
    intro i j
    dsimp only
    by_cases e : N.part i = N.part j
    · rw [e]
      exact (s _).property _ _
    · exact N.free _ _ (fun h => e (congrArg N.part h))
        (fun h => e (Quotient.sound (show ReflTransGen N.edge i j from .single h))) _ _⟩

def read (s : Solution R) (q : N.Part) : N.Options q := ⟨s.val q.out,s,rfl⟩

def assembleOptions (a : ∀ q, N.Options q) (q : N.Part) : Solution R :=
  Classical.choose (a q).property

theorem chosen (a : ∀ q, N.Options q) (q : N.Part) :
    (N.assembleOptions a q).val q.out = (a q).val := Classical.choose_spec (a q).property

def decompose : Solution R ≃ ∀ q, N.Options q where
  toFun := N.read
  invFun := fun a => N.patch (N.assembleOptions a)
  left_inv s := by
    apply Subtype.ext
    funext i
    exact N.agree (N.assembleOptions (N.read s) (N.part i)) s
      (N.out (N.part i)) (N.chosen _ _)
  right_inv a := by
    funext q
    apply Subtype.ext
    change (N.assembleOptions a (N.part q.out)).val q.out = (a q).val
    rw [out,chosen]

/-- Two assignments differing in a single root choice differ on every
position of its component and nowhere else. -/
theorem separate (q : N.Part) (s t : Solution R) (hne : s.val q.out ≠ t.val q.out) :
    ∃ u : Solution R, ∀ i, t.val i ≠ u.val i ↔ N.part i = q := by
  refine ⟨N.patch (fun q' => if q' = q then s else t),fun i => ?_⟩
  by_cases h : N.part i = q
  · have ne : s.val i ≠ t.val i :=
      fun he => hne (N.agree s t (h.trans (N.out q).symm) he)
    simp [patch,h,Ne.symm ne]
  · simp [patch,h]


theorem options_nonempty (s : Solution R) (q : N.Part) : Nonempty (N.Options q) :=
  ⟨N.read s q⟩

theorem factor_count [Fintype N.Part] :
    Nat.card (Solution R) = ∏ q : N.Part, Nat.card (N.Options q) := by
  rw [Nat.card_congr N.decompose,Nat.card_pi]

/-- Each observed component contributes its full root projection. -/
theorem observed_count {D : Type*} [Finite D] (s : Solution R)
    (T : Finset N.Part) (observe : Solution R → D)
    (see : ∀ u v, observe u = observe v → ∀ q ∈ T, u.val q.out = v.val q.out) :
    (∏ q ∈ T, Nat.card (N.Options q)) ≤ Nat.card D := by
  let extend (a : ∀ q : T, N.Options q.val) (i : N.Part) : N.Options i :=
    if h : i ∈ T then a ⟨i,h⟩ else N.read s i
  let F (a : ∀ q : T, N.Options q.val) := observe (N.decompose.symm (extend a))
  have hf : Function.Injective F := by
    intro a b he
    funext q
    have hh := see _ _ he q.val q.property
    have r : N.decompose (N.decompose.symm (extend a)) q.val =
        N.decompose (N.decompose.symm (extend b)) q.val := Subtype.ext hh
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at r
    simpa [extend,q.property] using r
  have hc := Nat.card_le_card_of_injective F hf
  rw [Nat.card_pi] at hc
  rwa [Finset.prod_subtype T (fun _ => Iff.rfl)]

end Network
end QIso.Consistency
