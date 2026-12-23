import Quasigroup.WittModel

/-! A weighted sum of two squares over every finite field. Each of the two value sets has strictly more than half the elements because zero has a unique square root. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Polar
open Module Parabolic Sesqui
universe v
variable {K X : Type v} [Field K] [AddCommGroup X] [Module K X]


theorem half_image [Fintype K] (f : K → K)
    (h : ∀ x y, f x = f y → x = y ∨ x = -y) :
    Fintype.card K < 2*(Finset.univ.image f).card := by
  let S := Finset.univ.image f
  let g := Function.invFun f
  let A := S.image g
  let D := S.image (fun a => -g a)
  have eq (x : K) : x = g (f x) ∨ x = -g (f x) :=
    h _ _ (Function.invFun_eq (show ∃ z, f z = f x from ⟨x,rfl⟩)).symm
  have mem (x : K) : f x ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have u : Finset.univ ⊆ A ∪ D := by
    intro x _
    rw [Finset.mem_union]
    exact (eq x).imp (fun k => Finset.mem_image.mpr ⟨_,mem x,k.symm⟩)
      (fun k => Finset.mem_image.mpr ⟨_,mem x,k.symm⟩)
  have e : g (f 0) = 0 := (eq 0).elim Eq.symm (fun h => by simpa using h)
  have p : 0 < (A ∩ D).card := by
    apply Finset.card_pos.mpr
    refine ⟨0,Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨_,mem 0,e⟩,?_⟩⟩
    exact Finset.mem_image.mpr ⟨_,mem 0,by rw [e,neg_zero]⟩
  have a := Finset.card_le_card u
  rw [Finset.card_univ] at a
  have b : A.card ≤ S.card := Finset.card_image_le
  have c : D.card ≤ S.card := Finset.card_image_le
  have l := Finset.card_union_add_card_inter A D
  change _ < 2*S.card
  omega

theorem squares [Finite K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (c : K) :
    ∃ x y : K, x*x*a + y*y*b + c = 0 := by
  letI := Fintype.ofFinite K
  let f := fun x : K => x*x*a
  let g := fun x : K => -(x*x*b) - c
  have u := half_image f (fun _ _ h => mul_self_eq_mul_self_iff.mp (mul_right_cancel₀ ha h))
  have v := half_image g (fun _ _ h => mul_self_eq_mul_self_iff.mp
    (mul_right_cancel₀ hb (neg_injective (sub_left_injective (b := c) h))))
  have meet : ¬Disjoint (Finset.univ.image f) (Finset.univ.image g) := by
    intro d
    have l := Finset.card_le_univ (Finset.univ.image f ∪ Finset.univ.image g)
    rw [Finset.card_union_of_disjoint d] at l
    omega
  obtain ⟨z,q,t⟩ := Finset.not_disjoint_iff.mp meet
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp q
  obtain ⟨y,_,e⟩ := Finset.mem_image.mp t
  exact ⟨x,y,by change f x + y*y*b + c = 0; rw [←e]; unfold g; ring⟩

end QIso.Polar

