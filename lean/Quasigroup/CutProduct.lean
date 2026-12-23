import Quasigroup.CutCompose

/-! Take products of sections of possibly different types. The same construction covers trimming several coordinates and discarding entire small factors. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cut
open Subgroup Factors Separation Moving
universe u v w z
variable {G : Type u} [Group G] {W : Type v} [Group W] {f : G →* W}
  {H U V : Subgroup G} {m n : ℕ}

variable {I : Type w} {X : I → Type u} [∀ i, Group (X i)]
  {Y : I → Type v} [∀ i, Group (Y i)]
namespace Section
variable (P : ∀ i, Section (X i) (Y i))

def box := Subgroup.pi Set.univ (fun i => (P i).domain)

def unbox : box P ≃* (∀ i, (P i).domain) where
  toFun g i := ⟨g.val i,g.property i trivial⟩
  invFun g := ⟨fun i => (g i).val,fun i _ => (g i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

def together : box P →* ∀ i, Y i where
  toFun g i := (P i).map (unbox P g i)
  map_one' := funext fun i => (P i).map.map_one
  map_mul' x y := funext fun i => (P i).map.map_mul (unbox P x i) (unbox P y i)

theorem all_onto : Function.Surjective (together P) := by
  intro y
  choose x a using fun i => (P i).onto (y i)
  exact ⟨(unbox P).symm x,funext a⟩

def kernels : (together P).ker →* ∀ i, (P i).map.ker where
  toFun x i := ⟨unbox P x.val i,congrFun (MonoidHom.mem_ker.mp x.property) i⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem embed : Function.Injective (kernels P) := by
  intro x y e
  apply Subtype.ext
  apply (unbox P).injective
  exact funext (fun i => congrArg (fun u : (P i).map.ker => u.val) (congrFun e i))

variable [Fintype I]

theorem all_small : IsSolvable (together P).ker := by
  letI : ∀ i, IsSolvable (P i).map.ker := fun i => (P i).small
  haveI : IsSolvable (∀ i, (P i).map.ker) := Factors.soluble_pi
  exact solvable_of_solvable_injective (embed P)

def family : Section (∀ i, X i) (∀ i, Y i) :=
  ⟨box P,together P,all_onto P,all_small P⟩

theorem exact_price [∀ i, Finite (X i)] :
    (family P).domain.index = ∏ i, (P i).domain.index := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := box P))
  change (box P).index * Nat.card (box P) = _ * Nat.card (box P)
  rw [index_mul_card,Nat.card_congr (unbox P).toEquiv,Nat.card_pi,Nat.card_pi,
    ←Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => (index_mul_card _).symm

end Section

end QIso.Cut

