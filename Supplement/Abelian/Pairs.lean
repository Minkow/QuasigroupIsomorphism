import Supplement.Abelian.Labels

/-!
# Recording independent parameters on unordered pairs

Orient each pair once. A sum encodes all the parameters if an additive
operation reads any one summand injectively and annihilates all the
others. No basis or eigenvalue choices are needed.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Commuting
universe u v w
variable {V : Type u} [AddCommGroup V] {G : Type v} [Group G]
open Finset
universe t
variable {I : Type v} [Fintype I] {T : Type t}

theorem pairs (A : AddSubgroup V) [Finite A] (f : I → I → T → V)
    (mem : ∀ i j a, f i j a ∈ A)
    (read : ∀ i j, i ≠ j → ∃ P : V →+ V, Function.Injective (fun a => P (f i j a)) ∧
      ∀ u v a, (u ≠ i ∧ v ≠ i) ∨ (u ≠ j ∧ v ≠ j) → P (f u v a) = 0) :
    Nat.card T ^ (Fintype.card I).choose 2 ≤ Nat.card A := by
  let g : I → Unit → V := fun _ _ => 0
  have p (i : I) : ∃ Q : V →+ V, Function.Injective (fun a => Q (g i a)) ∧
      ∀ j, j ≠ i → ∀ a, Q (g j a) = 0 :=
    ⟨0,fun _ _ _ => Subsingleton.elim _ _,fun _ _ _ => rfl⟩
  have b := labels A f g mem (fun _ _ => A.zero_mem) p (by
    intro i j d
    obtain ⟨P,u,v⟩ := read i j d
    exact ⟨P,u,v,fun _ _ => map_zero P⟩)
  rwa [show Nat.card Unit = 1 from Nat.card_unique,one_pow,mul_one] at b

variable {B : Type w} [Ring B] {R : G →* B} {x y : G}

def cut (R : G →* B) (x : G) : B →+ B :=
  AddMonoidHom.id B - (AddMonoidHom.mulLeft (R x)).comp (AddMonoidHom.mulRight (R x⁻¹))

theorem cut_apply (R : G →* B) (x y : G) :
    cut R x (R y) = R y - R (MulAut.conj x y) := by
  change R y - R x * (R y * R x⁻¹) = _
  rw [MulAut.conj_apply,map_mul,map_mul,mul_assoc]

def pairCut (R : G →* B) (x y : G) : B →+ B := (cut R x).comp (cut R y)

theorem cut_product (R : G →* B) {u v : G} (a : Commute x v) (b : Commute y u)
    (c : Commute x y) : pairCut R x y (R (u*v)) =
      (R u - R (MulAut.conj x u)) * (R v - R (MulAut.conj y v)) := by
  have fix {r s : G} (h : Commute r s) : MulAut.conj r s = s :=
    mul_inv_eq_of_eq_mul h.eq
  have m := (c.mul_right a).mul_right c.inv_right
  have d : MulAut.conj x (MulAut.conj y v) = MulAut.conj y v := fix m
  rw [pairCut,AddMonoidHom.comp_apply,cut_apply,map_sub,cut_apply,cut_apply,
    map_mul (MulAut.conj y),fix b,map_mul (MulAut.conj x),fix a,map_mul (MulAut.conj x),
    d,map_mul R,map_mul R,map_mul R,map_mul R,sub_mul,mul_sub,mul_sub]
  abel

theorem cut_zero (R : G →* B) {z : G} (c : Commute x y) (e : Commute x z ∨ Commute y z) :
    pairCut R x y (R z) = 0 := by
  rw [pairCut,AddMonoidHom.comp_apply,cut_apply]
  rcases e with a|b
  · have f : MulAut.conj x z = z := mul_inv_eq_of_eq_mul a.eq
    have t : MulAut.conj x (MulAut.conj y z) = MulAut.conj y z :=
      mul_inv_eq_of_eq_mul ((c.mul_right a).mul_right c.inv_right).eq
    rw [map_sub,cut_apply,cut_apply,f,t,sub_self,sub_self,sub_zero]
  have f : MulAut.conj y z = z := mul_inv_eq_of_eq_mul b.eq
  rw [f,sub_self,map_zero]

end QIso.Supplement.Commuting
