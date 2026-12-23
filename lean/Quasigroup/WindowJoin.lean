import Quasigroup.WindowRepack

/-! Lifting a subspace of the quotient. The old representatives are
only additive in the original observation. The new ones, prior to
shortening, are additive in formal coordinates. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Entropy.Window.Space
open Law Prob
variable {G V U Ω : Type*} [AddCommGroup G] [AddCommGroup V] [AddCommGroup U]
    {W : Window G} {r b s : ℕ} (S : W.Space V r)
    {cap : 2*b+r ≤ W.radius} {hr : 2*r ≤ W.radius}
    (T : (S.reduce cap hr).Space U s)

variable (hs : s ≤ b) (add : ∀ a c, T.rep (a+c) = T.rep a + T.rep c) (zero : T.rep 0 = 0)

def join : W.Space (V × U) (r+s) where
  rep a := S.rep a.1 + T.rep a.2
  short a := (W.add _ _).trans (Nat.add_le_add (S.short _) (T.short _))
  zero := by
    change W.view (S.rep 0 + T.rep 0) = _
    rw [zero,add_zero,S.zero]
  plus a c := by
    have ht : ∀ x, W.size (T.rep x) ≤ s := T.short
    have h₁ := ht a.2
    have h₂ := ht c.2
    have h₃ := (W.add _ _).trans (Nat.add_le_add h₁ h₂)
    have h₄ := (W.add _ _).trans (Nat.add_le_add (S.short a.1) (S.short c.1))
    rw [Prod.fst_add,Prod.snd_add,add,add_add_add_comm (S.rep a.1) (T.rep a.2)]
    exact W.merge ((S.short _).trans (by omega)) (by omega) (by omega) (by omega)
      (S.plus _ _) rfl
  unique := by
    intro a c e
    have ha := S.short a.1
    have hc := S.short c.1
    have hx : W.size (T.rep a.2) ≤ s := T.short _
    have hy : W.size (T.rep c.2) ≤ s := T.short _
    have e' : W.view (S.rep a.1+T.rep a.2) = W.view (S.rep c.1+T.rep c.2) := e
    have hz := W.add (S.rep c.1) (T.rep c.2)
    have labels : S.label (T.rep a.2) = S.label (T.rep c.2) := by
      have e₁ := S.same (x := S.rep c.1+T.rep c.2) (y := T.rep a.2) (i := a.1)
        (by omega) (by omega) hr (by rw [Match,add_comm (T.rep _)]; exact e'.symm)
      have e₂ := S.same (x := S.rep c.1+T.rep c.2) (y := T.rep c.2) (i := c.1)
        (by omega) (by omega) hr (by rw [Match,add_comm (T.rep _)])
      exact e₁.symm.trans e₂
    have same : a.2 = c.2 := T.unique labels
    rw [same] at e'
    exact Prod.ext (S.unique ((W.translate _ _ _ (by omega) (by omega) (by omega)).mp e')) same

include hs add zero

theorem join_same {x y : G} (hx : W.size x ≤ 2) (hy : W.size y ≤ 2)
    (room : 2+s ≤ b) (large : 2*s ≤ b) (stable : 2*(r+s) ≤ W.radius) :
    (S.join T hs add zero).label x = (S.join T hs add zero).label y ↔
      T.label x = T.label y := by
  have hx' : (S.reduce cap hr).size x ≤ 2 := hx
  have hy' : (S.reduce cap hr).size y ≤ 2 := hy
  rw [(S.join T hs add zero).same_iff (by omega) (by omega) stable,
    T.same_iff (hx'.trans (by exact (show 2 ≤ b by omega)))
      ((Nat.add_le_add_right hy' _).trans room) large]
  have e (i : V) (j : U) :
      (S.join T hs add zero).Match x y (i,j) ↔ S.Match x (y+T.rep j) i := by
    change W.view x = W.view (y+(S.rep i+T.rep j)) ↔ W.view x = W.view (y+T.rep j+S.rep i)
    rw [add_comm (S.rep i),add_assoc]
  have eq (j : U) : T.Match x y j ↔ ∃ i, S.Match x (y+T.rep j) i := by
    have h₁ : W.size (T.rep j) ≤ s := T.short j
    have h₂ := W.add y (T.rep j)
    exact S.same_iff (by omega) (by omega) hr
  constructor
  · rintro ⟨⟨i,j⟩,h⟩
    exact ⟨j,(eq j).mpr ⟨i,(e i j).mp h⟩⟩
  · rintro ⟨j,h⟩
    obtain ⟨i,hi⟩ := (eq j).mp h
    exact ⟨(i,j),(e i j).mpr hi⟩

theorem join_generated {X : Ω → G} (hx : W.Fits X 1) (h : S.Generated X)
    (k : T.Generated X) (room : 2 ≤ W.radius) :
    (S.join T hs add zero).Generated X := by
  let J := S.join T hs add zero
  let K := AddSubgroup.closure (J.atoms X)
  have first (i : V) : (i,(0:U)) ∈ K := by
    have hi : i ∈ AddSubgroup.closure (S.atoms X) := by rw [h]; trivial
    induction hi using AddSubgroup.closure_induction with
    | mem i hi =>
      obtain ⟨a,c,e⟩ := hi
      apply AddSubgroup.subset_closure
      exact ⟨a,c,by change _ = W.view (S.rep i+T.rep 0); rwa [zero,add_zero]⟩
    | zero => exact K.zero_mem
    | add i j _ _ p q =>
      simpa only [Prod.mk_add_mk,add_zero] using K.add_mem p q
    | neg _ _ p => simpa only [Prod.neg_mk,neg_zero] using K.neg_mem p
  have second (j : U) : ((0:V),j) ∈ K := by
    have hj : j ∈ AddSubgroup.closure (T.atoms X) := by rw [k]; trivial
    induction hj using AddSubgroup.closure_induction with
    | mem j hj =>
      obtain ⟨a,c,e⟩ := hj
      have hd := (W.sub _ _).trans (Nat.add_le_add (hx a) (hx c))
      have ht : W.size (T.rep j) ≤ s := T.short _
      change S.label (X a-X c) = S.label (T.rep j) at e
      obtain ⟨i,hi⟩ := S.witness (by omega) (by omega) e
      have both : (i,j) ∈ K := by
        apply AddSubgroup.subset_closure
        exact ⟨a,c,by change _ = W.view (S.rep i+T.rep j); rw [add_comm]; exact hi⟩
      simpa only [Prod.mk_sub_mk,sub_self,sub_zero] using K.sub_mem both (first i)
    | zero => exact K.zero_mem
    | add i j _ _ p q => simpa only [Prod.mk_add_mk,add_zero] using K.add_mem p q
    | neg _ _ p => simpa only [Prod.neg_mk,neg_zero] using K.neg_mem p
  apply top_unique
  rintro ⟨i,j⟩ _
  simpa only [Prod.mk_add_mk,zero_add,add_zero] using K.add_mem (first i) (second j)

end QIso.Entropy.Window.Space
