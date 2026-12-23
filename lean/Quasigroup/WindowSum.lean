import Quasigroup.WindowPresentation

/-!
# Intersection and sum in a local window

The temporary sum is allowed twice the length. Its logarithmic order
obeys the modular identity, whether or not it admits short recoding.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Entropy.Window
universe u
variable {G : Type u} {V U H : Type*} [AddCommGroup G] [AddCommGroup V] [AddCommGroup U]
  [AddCommGroup H] {W : Window G} {s r : ℕ} {C D : Set G}

def sumCode (W : Window G) (r : ℕ) (C D : Set G) : Set G :=
  {a | ∃ x y, W.size x ≤ r ∧ W.size y ≤ r ∧ W.view x ∈ C ∧ W.view y ∈ D ∧
    W.view (x+y) = a}

def length (W : Window G) (r : ℕ) (C : Set G) : Prop :=
  ∃ (V : Type u) (_ : AddCommGroup V) (_ : Finite V) (S : W.Space V r), S.code = C

namespace Space
variable (S : W.Space V r) (T : W.Space U r)

theorem sum_code (cap : 2*r ≤ W.radius) :
    (S.sumTable T ⟨cap,cap⟩).actual.code = W.sumCode r S.code T.code := by
  let P := S.sumTable T ⟨cap,cap⟩
  ext a
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨⟨i,j⟩,rfl⟩ := P.onto z
    exact ⟨S.rep i,T.rep j,S.short i,T.short j,⟨i,rfl⟩,⟨j,rfl⟩,(P.lift_law (i,j)).symm⟩
  · rintro ⟨x,y,hx,hy,⟨i,hi⟩,⟨j,hj⟩,rfl⟩
    exact ⟨P.project (i,j),(P.lift_law _).trans
      (W.merge ((S.short _).trans (by omega)) (hx.trans (by omega))
        ((T.short _).trans (by omega)) (hy.trans (by omega)) hi hj)⟩

theorem left_code : S.code ⊆ W.sumCode r S.code T.code := by
  rintro _ ⟨i,rfl⟩
  exact ⟨S.rep i,0,S.short i,W.zero.le.trans (Nat.zero_le _),
    ⟨i,rfl⟩,T.code_zero,congrArg W.view (add_zero _)⟩

theorem right_code : T.code ⊆ W.sumCode r S.code T.code := by
  rintro _ ⟨i,rfl⟩
  exact ⟨0,T.rep i,W.zero.le.trans (Nat.zero_le _),T.short i,
    S.code_zero,⟨i,rfl⟩,congrArg W.view (zero_add _)⟩

variable (J : W.Space H s)

theorem spans_code (hr : r ≤ W.radius) (hs : s ≤ W.radius)
    (sum : J.code = W.sumCode r S.code T.code) :
    J.cut S hs hr ⊔ J.cut T hs hr = ⊤ := by
  apply top_unique
  intro z _
  have hz : W.view (J.rep z) ∈ W.sumCode r S.code T.code := sum ▸ (show
    W.view (J.rep z) ∈ J.code from ⟨z,rfl⟩)
  obtain ⟨x,y,hx,hy,h₁,h₂,he⟩ := hz
  obtain ⟨i,hi⟩ := (show W.view x ∈ J.code from sum.symm ▸ S.left_code T h₁)
  obtain ⟨j,hj⟩ := (show W.view y ∈ J.code from sum.symm ▸ S.right_code T h₂)
  have hi' : W.view (J.rep i) = W.view x := hi
  have hj' : W.view (J.rep j) = W.view y := hj
  refine AddSubgroup.mem_sup'.mpr
    ⟨⟨i,show W.view (J.rep i) ∈ S.code from hi'.symm ▸ h₁⟩,
     ⟨j,show W.view (J.rep j) ∈ T.code from hj'.symm ▸ h₂⟩,?_⟩
  apply J.unique
  exact (J.plus i j).trans ((W.merge ((J.short _).trans hs) (hx.trans hr)
      ((J.short _).trans hs) (hy.trans hr) hi hj).trans he)

theorem restrict_inf (A B : AddSubgroup H) :
    (J.restrict (A ⊓ B)).code = (J.restrict A).code ∩ (J.restrict B).code := by
  ext z
  constructor
  · rintro ⟨⟨x,hx⟩,rfl⟩
    exact ⟨⟨⟨x,hx.1⟩,rfl⟩,⟨⟨x,hx.2⟩,rfl⟩⟩
  · rintro ⟨⟨⟨x,hx⟩,rfl⟩,⟨⟨y,hy⟩,he⟩⟩
    have eq : y = x := J.unique he
    subst y
    exact ⟨⟨x,hx,hy⟩,rfl⟩

theorem order_identity [Finite H] (hr : r ≤ W.radius) (hs : s ≤ W.radius)
    (sum : J.code = W.sumCode r S.code T.code) :
    Real.logb 2 (S.code ∩ T.code).ncard + Real.logb 2 J.code.ncard =
      Real.logb 2 S.code.ncard + Real.logb 2 T.code.ncard := by
  let A := J.cut S hs hr
  let B := J.cut T hs hr
  have ha : (J.restrict A).code = S.code :=
    (J.cut_code S hs hr).trans (Set.inter_eq_right.mpr (sum.symm ▸ S.left_code T))
  have hb : (J.restrict B).code = T.code :=
    (J.cut_code T hs hr).trans (Set.inter_eq_right.mpr (sum.symm ▸ S.right_code T))
  have ht : A ⊔ B = ⊤ := S.spans_code T J hr hs sum
  have hm := modular A B
  rw [ht] at hm
  unfold bits at hm
  rw [AddSubgroup.card_top] at hm
  rw [← ha,← hb,← J.restrict_inf,code_card,code_card,code_card,code_card]
  exact hm

end Space

namespace length
variable (hc : W.length r C) (hd : W.length r D)

include hc hd
theorem inter (hr : r ≤ W.radius) : W.length r (C ∩ D) := by
  obtain ⟨V,g,f,S,rfl⟩ := hc
  obtain ⟨U,h,k,T,rfl⟩ := hd
  exact ⟨_,_,inferInstance,_,S.cut_code T hr hr⟩

theorem sum (hr : 2*r ≤ W.radius) : W.length (r+r) (W.sumCode r C D) := by
  obtain ⟨V,g,f,S,rfl⟩ := hc
  obtain ⟨U,h,k,T,rfl⟩ := hd
  exact ⟨_,_,inferInstance,_,S.sum_code T hr⟩

theorem contains : C ⊆ W.sumCode r C D ∧ D ⊆ W.sumCode r C D := by
  obtain ⟨V,g,f,S,rfl⟩ := hc
  obtain ⟨U,h,k,T,rfl⟩ := hd
  exact ⟨S.left_code T,S.right_code T⟩

theorem order (hr : 2*r ≤ W.radius) :
    Real.logb 2 (C ∩ D).ncard + Real.logb 2 (W.sumCode r C D).ncard =
      Real.logb 2 C.ncard + Real.logb 2 D.ncard := by
  obtain ⟨H,i,j,J,e⟩ := hc.sum hd hr
  obtain ⟨V,g,f,S,rfl⟩ := hc
  obtain ⟨U,h,k,T,rfl⟩ := hd
  rw [← e]
  exact S.order_identity T J (by omega) (by omega) e
end length
end QIso.Entropy.Window
