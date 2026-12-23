import Quasigroup.ThreeBlocks
import Mathlib.GroupTheory.PGroup

/-! The full unitriangular radical, with its order. An arbitrary
subgroup of the specified linear group can be intersected with
this radical, avoiding equations for its center. -/
noncomputable section
set_option autoImplicit false
namespace QIso.BlockTest
open Matrix
universe u v w t r
variable {K : Type u} [CommRing K] {I : Type v} {J : Type w} {L : Type t}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]

namespace Tri
variable {A A' : Matrix I I K} {B B' : Matrix J J K} {C C' : Matrix L L K}
  {X X' : Matrix I J K} {Y Y' : Matrix J L K} {Z Z' : Matrix I L K}

def undo (X : Matrix I J K) (Y : Matrix J L K) (Z : Matrix I L K) :=
  unip (-X) (-Y) (-(X*(-Y)+Z))

theorem cancel : unip X Y Z * undo X Y Z = 1 := by
  rw [undo,unip_mul,neg_add_cancel,neg_add_cancel,neg_add_cancel]
  exact mat_one

theorem reverse_cancel : undo X Y Z * unip X Y Z = 1 := by
  rw [undo,unip_mul,add_neg_cancel,add_neg_cancel]
  rw [show Z + (-X * Y + -(X * -Y + Z)) = 0 by rw [Matrix.neg_mul,Matrix.mul_neg]; abel]
  exact mat_one

def unit (X : Matrix I J K) (Y : Matrix J L K) (Z : Matrix I L K) : (Big K I J L)ˣ :=
  ⟨unip X Y Z,undo X Y Z,cancel,reverse_cancel⟩

def radical (K I J L : Type*) [CommRing K] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L] : Subgroup (Big K I J L)ˣ where
  carrier := {u | ∃ X Y Z, u.val = unip X Y Z}
  one_mem' := ⟨0,0,0,mat_one.symm⟩
  mul_mem' := by
    rintro a b ⟨X,Y,Z,h⟩ ⟨X',Y',Z',k⟩
    exact ⟨_,_,_,(congrArg₂ (· * ·) h k).trans unip_mul⟩
  inv_mem' := by
    rintro a ⟨X,Y,Z,h⟩
    have t : a = unit X Y Z := Units.ext h
    subst a
    exact ⟨_,_,_,rfl⟩

def parameters (K I J L : Type*) [CommRing K] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L] :
    Matrix I J K × Matrix J L K × Matrix I L K ≃ radical K I J L :=
  Equiv.ofBijective (fun b => ⟨unit b.1 b.2.1 b.2.2,_,_,_,rfl⟩) (by
    constructor
    · rintro ⟨X,Y,Z⟩ ⟨X',Y',Z'⟩ h
      have k : unip X Y Z = unip X' Y' Z' := congrArg (fun u => u.val.val) h
      obtain ⟨_,_,_,rfl,rfl,rfl⟩ := mat_eq.mp k
      rfl
    rintro ⟨u,X,Y,Z,h⟩
    exact ⟨⟨X,Y,Z⟩,Subtype.ext (Units.ext h.symm)⟩)

omit [CommRing K] [DecidableEq I] [DecidableEq J] in
theorem rectangle_size : Nat.card (Matrix I J K) = (Nat.card K)^(Nat.card J*Nat.card I) := by
  rw [Nat.card_congr Matrix.of.symm,Nat.card_fun,Nat.card_fun,pow_mul]

def entries (I J L : Type*) :=
  Nat.card J*Nat.card I + Nat.card L*Nat.card J + Nat.card L*Nat.card I

theorem order [Finite K] :
    Nat.card (radical K I J L) = (Nat.card K)^(entries I J L) := by
  letI : Finite (Matrix I J K) := Finite.of_equiv _ Matrix.of
  letI : Finite (Matrix J L K) := Finite.of_equiv _ Matrix.of
  letI : Finite (Matrix I L K) := Finite.of_equiv _ Matrix.of
  rw [Nat.card_congr (parameters K I J L).symm,Nat.card_prod,Nat.card_prod,rectangle_size,
    rectangle_size,rectangle_size,entries,pow_add,pow_add,mul_assoc]

theorem power [Finite K] {p f : ℕ} (q : Nat.card K = p^f) :
    IsPGroup p (radical K I J L) :=
  IsPGroup.of_card (n := f*entries I J L) (by rw [order,q,pow_mul])

end Tri
end QIso.BlockTest
