import Supplement.Abelian.Difference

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
  let J := powersetCard 2 (univ : Finset I)
  have q (s : J) := (mem_powersetCard.mp s.property).2
  choose i j h e using fun s : J => card_eq_two.mp (q s)
  let F (g : J → T) (s : J) := f (i s) (j s) (g s)
  let code (g : J → T) : A := ⟨∑ s : J, F g s,A.sum_mem (fun _ _ => mem _ _ _)⟩
  have inj : Function.Injective code := by
    intro g k u
    funext s
    obtain ⟨P,b,c⟩ := read _ _ (h s)
    have get (z : J → T) : P (code z).val = P (f (i s) (j s) (z s)) := by
      change P (∑ t : J, F z t) = _
      rw [map_sum,sum_eq_single_of_mem s (mem_univ _)]
      intro t _ n
      apply c
      by_contra bad
      apply n
      apply Subtype.ext
      symm
      apply eq_of_subset_of_card_le _ (by rw [q,q])
      rw [e s,e t]
      simp only [subset_iff,mem_insert,mem_singleton]
      grind
    exact b ((get g).symm.trans ((congrArg (fun w : A => P w.val) u).trans (get k)))
  have w := Nat.card_le_card_of_injective _ inj
  simpa only [Nat.card_fun,Nat.card_eq_fintype_card (α := J),J,Fintype.card_coe,
    card_powersetCard,card_univ] using w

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
