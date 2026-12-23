import Quasigroup.SignedPush

/-! Select an arbitrary set of signed coordinates. Linear groups use
one half for each parameter, while groups with a form can use both. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}
local notation "End" => AddMonoid.End

def axes (K : Type u) [Field K] (L : Set (Side × I)) : Set (V I K) :=
  {v | ∃ d i, (d,i) ∈ L ∧ ∃ x : K, v = atom d i x}

def band (K : Type u) [Field K] (L : Set (Side × I)) : AddSubgroup (V I K) :=
  AddSubgroup.closure (axes K L)

def basis (K : Type u) [Field K] (L : Set (Side × I)) : Set (band K L) :=
  (band K L).subtype ⁻¹' axes K L

theorem spans (K : Type u) [Field K] (L : Set (Side × I)) :
    AddSubgroup.closure (basis K L) = ⊤ :=
  AddSubgroup.closure_preimage_eq_top _

def Away (L : Set (Side × I)) (i : I) := ∀ d k, (d,k) ∈ L → k ≠ i

variable {L : Set (Side × I)}

def axis (m : (d,i) ∈ L) (x : K) : band K L :=
  ⟨atom d i x,AddSubgroup.subset_closure ⟨d,i,m,x,rfl⟩⟩

theorem band_induction {P : V I K → Prop} (h : ∀ d i, (d,i) ∈ L → ∀ x : K, P (atom d i x))
    (z : P 0) (a : ∀ x y, P x → P y → P (x+y)) (n : ∀ x, P x → P (-x))
    (v : band K L) : P v.val := by
  rcases v with ⟨v,m⟩
  change P v
  change v ∈ AddSubgroup.closure (axes K L) at m
  induction m using AddSubgroup.closure_induction with
  | mem x hx => obtain ⟨d,i,g,t,rfl⟩ := hx; exact h d i g t
  | zero => exact z
  | add x y _ _ p q => exact a x y p q
  | neg x _ p => exact n x p

theorem Away.zero (h : Away L i) (d : Side) (v : band K L) : row d i v.val = 0 := by
  apply band_induction (P := fun v => row d i v = 0) _ (map_zero _) _ _ v
  · exact fun e j m x => row_away _ _ (h _ _ m).symm x
  · intro x y p q; rw [map_add,p,q,add_zero]
  intro x p; rw [map_neg,p,neg_zero]

variable [Fintype I]

theorem Away.vanish (h : Away L i) (s : Shape K) (d : Side) (v : band K L) (x : K) :
    signal s v.val (atom d i x) = 0 := by
  apply band_induction (P := fun a => signal s a (atom d i x) = 0) _ _ _ _ v
  · exact fun e j m t => remote _ _ _ (h _ _ m) t x
  · rw [map_zero,AddMonoidHom.zero_apply]
  · intro a b p q; rw [map_add,AddMonoidHom.add_apply,p,q,add_zero]
  intro a p; rw [map_neg,AddMonoidHom.neg_apply,p,neg_zero]


end QIso.Signed
