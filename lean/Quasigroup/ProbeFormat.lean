import Quasigroup.ComponentTheorem
import Quasigroup.OrbitGeometry

/-! All endpoint and contraction tests on a settled rank. Values
of a test outside the specified arities are immaterial. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Probe
open Finset Prefix Rank
universe u
variable {X : Type u} [DecidableEq X] {C b j l k : ℕ}

abbrev Kind (b C : ℕ) := Bool ⊕ Bool × Fin (b+1) × Fin (C^(b+3))

def params : Kind b C → ℕ
  | .inl _ => 1
  | .inr (false,_,_) => 2
  | .inr (true,j,_) => j.val+1

def arityV : Kind b C → ℕ
  | .inl _ => 1
  | .inr (false,j,_) => j.val
  | .inr (true,_,_) => 2

theorem formats (b C : ℕ) : Fintype.card (Kind b C) = 2 + 2*(b+1)*C^(b+3) := by
  simp only [Kind,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,mul_assoc]

theorem arity (a : Kind b C) : params a + arityV a ≤ b+3 := by
  rcases a with x|⟨_|_,j,l⟩ <;> simp only [params,arityV] <;> omega

def ends (Q : Rank X) (S : Finset X) (x y : X) (l : ℕ) (L : List X) :=
  ∃ a t : ↥S, a.val = x ∧ t.val = y ∧
    liftTest (inclusion S) ((Q.pull (inclusion S)).Long a t l) L

def base (Q : Rank X) (S : Finset X) (v : List X) (l : ℕ) (L : List X) :=
  ∃ B : Finset (↥S), B.image (inclusion S) = v.toFinset ∧ B.card = v.length ∧
    (Q.pull (inclusion S)).r B = B.card ∧
    liftTest (inclusion S) ((Q.pull (inclusion S)).Ends B l) L

theorem ends_value (Q : Rank X) (S : Finset X) (x y : ↥S) (l : ℕ) :
    ends Q S x.val y.val l =
      liftTest (inclusion S) ((Q.pull (inclusion S)).Long x y l) := by
  funext L
  apply propext
  refine ⟨?_,fun h => ⟨x,y,rfl,rfl,h⟩⟩
  rintro ⟨a,t,u,v,h⟩
  rwa [← Subtype.ext u,← Subtype.ext v]

theorem base_value (Q : Rank X) (S : Finset X) (B : Finset (↥S)) (l : ℕ)
    (free : (Q.pull (inclusion S)).r B = B.card) :
    base Q S (B.toList.map (inclusion S)) l =
      liftTest (inclusion S) ((Q.pull (inclusion S)).Ends B l) := by
  funext L
  apply propext
  unfold base
  rw [Rank.list_image,toList_toFinset,List.length_map,length_toList]
  refine ⟨?_,fun h => ⟨B,rfl,rfl,free,h⟩⟩
  rintro ⟨T,eq,_,_,h⟩
  rwa [← image_injective (inclusion S).injective eq]

variable [Fintype X]

def check (Q : Rank X) (k : ℕ) : Kind b C → List X → List X → Prop
  | .inl false,[x] => Q.oneNeighbor k x
  | .inl true,[x] => fun L => ∃ y, L = [y] ∧ ¬Q.Has ∅ x ∧ Q.Connected (2*k) x y
  | .inr (false,_,j),[x,y] => ends Q (Q.part (2*k) x) x y (j.val-1)
  | .inr (true,_,j),x::v => base Q (Q.part (2*k) x) v (j.val-1)
  | _,_ => fun _ => False

def Passed (Q : Rank X) (k b C : ℕ) :=
  ∀ (a : Kind b C) (P : List X), P.length = params a →
    Captures C (params a) (arityV a) Q P.toFinset (check Q k a P)

theorem Passed.neighbor {Q : Rank X} (h : Passed Q k b C) : Q.NeighborTest k C :=
  fun x => h (.inl false) [x] rfl

end QIso.Geometry.Probe
