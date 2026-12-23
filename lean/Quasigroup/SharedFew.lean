import Quasigroup.RestrictionComplete

/-! Per-target image counts. They constrain only compatible maps. Extraneous entries in an image list are allowed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shared
open Finset
universe u v w i j s t a b c
variable {Ω : Type u} {J : Type v} {A : Type w} {B : Type i} {I : Type j}
  {R : Ω → Prop} {D : J → Ω → Prop} {n m k r : ℕ} {f : Ω → A} {g : Ω → B}

def Few (R : Ω → Prop) (n : ℕ) (f : Ω → A) : Prop :=
  ∃ S : Finset A, S.card ≤ n ∧ ∀ e, R e → f e ∈ S

def Narrow (D : J → Ω → Prop) (k : ℕ) (f : Ω → A) := ∀ j, Few (D j) (2^k) f

theorem Few.weaken (h : Few R n f) (l : n ≤ m) : Few R m f :=
  let ⟨S,b,v⟩ := h
  ⟨S,b.trans l,v⟩

theorem Few.refine (h : Few R n f)
    (a : ∀ e t, R e → R t → f e = f t → g e = g t) : Few R n g := by
  by_cases z : ∃ e, R e
  · obtain ⟨x,_⟩ := z
    obtain ⟨S,b,v⟩ := h
    have alt (y : A) : ∃ e, (∃ t, R t ∧ f t = y) → R e ∧ f e = y := by
      by_cases u : ∃ t, R t ∧ f t = y
      · exact ⟨u.choose,fun _ => u.choose_spec⟩
      exact ⟨x,fun w => (u w).elim⟩
    choose t o using alt
    refine ⟨S.image (g ∘ t),card_image_le.trans b,fun e u => ?_⟩
    have c := o (f e) ⟨e,u,rfl⟩
    exact mem_image.mpr ⟨f e,v e u,a _ e c.1 u c.2⟩
  exact ⟨∅,Nat.zero_le _,fun e u => (z ⟨e,u⟩).elim⟩

theorem Few.map (h : Few R n f) (y : A → B) : Few R n (fun e => y (f e)) :=
  h.refine (fun _ _ _ _ t => congrArg y t)

theorem Few.prod (h : Few R n f) (l : Few R m g) :
    Few R (n*m) (fun e => (f e,g e)) := by
  obtain ⟨S,b,v⟩ := h
  obtain ⟨T,c,w⟩ := l
  exact ⟨S ×ˢ T,by rw [card_product]; exact Nat.mul_le_mul b c,
    fun e u => mem_product.mpr ⟨v e u,w e u⟩⟩

theorem Few.pi [Fintype I] {V : I → Type i} {F : ∀ j, Ω → V j}
    (h : ∀ j, Few R n (F j)) : Few R (n^Fintype.card I) (fun e j => F j e) := by
  choose S b v using h
  refine ⟨Fintype.piFinset S,?_,fun e u => Fintype.mem_piFinset.mpr (fun j => v j e u)⟩
  rw [Fintype.card_piFinset]
  exact (prod_le_prod' fun j _ => b j).trans_eq (by simp)

theorem Narrow.weaken (h : Narrow D k f) (l : k ≤ r) : Narrow D r f :=
  fun j => (h j).weaken (Nat.pow_le_pow_right (by decide) l)

theorem Narrow.map (h : Narrow D k f) (y : A → B) : Narrow D k (fun e => y (f e)) :=
  fun j => (h j).map y

end QIso.Shared

