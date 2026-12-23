import Quasigroup.WordCanonical

/-! Naturality of the optimizer under an isomorphism of short words.
The change of coordinates is forced entry by entry. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Words
open Entropy
universe u
variable {A B V U : Type u} {s r : ℕ} {R : Rules A s} {D : Rules B s}
  [AddCommGroup V] [AddCommGroup U]

structure Iso (R : Rules A s) (D : Rules B s) where
  e : A ≃ B
  same : ∀ x y, x.card ≤ s → y.card ≤ s →
    (R.same x y ↔ D.same (x.map e) (y.map e))

namespace Iso
variable (q : Iso R D)

theorem left (x : Multiset A) : (x.map q.e).map q.e.symm = x := by
  simp [Multiset.map_map]

theorem right (x : Multiset B) : (x.map q.e.symm).map q.e = x := by
  simp [Multiset.map_map]

def symm : Iso D R where
  e := q.e.symm
  same x y hx hy := by
    have h := q.same (x.map q.e.symm) (y.map q.e.symm) (by simpa using hx) (by simpa using hy)
    rwa [right,right,iff_comm] at h

include q in
theorem values (r : ℕ) (hr : r ≤ s) :
    (R.values r).ncard = (D.values r).ncard := by
  let f : Set (Multiset A) → Set (Multiset B) := fun v => Multiset.map q.e '' v
  have hi : Function.Injective f := by
    have h : Function.LeftInverse (fun v => Multiset.map q.e.symm '' v) f := by
      intro u
      dsimp only [f]
      rw [Set.image_image]
      simp only [left,Set.image_id']
    exact h.injective
  have he (w : Multiset A) (hw : w.card ≤ r) : f (R.value w) = D.value (w.map q.e) := by
    ext y
    constructor
    · rintro ⟨x,⟨hx,h⟩,rfl⟩
      exact ⟨by simpa using hx,(q.same _ _ (hw.trans hr) hx).mp h⟩
    · rintro ⟨hy,h⟩
      have hx : (y.map q.e.symm).card ≤ s := by simpa using hy
      exact ⟨_,⟨hx,(q.same _ _ (hw.trans hr) hx).mpr (by rw [right]; exact h)⟩,q.right y⟩
  have eq : f '' R.values r = D.values r := by
    ext v
    constructor
    · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
      exact ⟨_,by change (w.map q.e).card ≤ r; rw [Multiset.card_map]; exact hw,(he w hw).symm⟩
    · rintro ⟨w,hw,rfl⟩
      have hl : (w.map q.e.symm).card ≤ r := by rw [Multiset.card_map]; exact hw
      exact ⟨_,⟨_,hl,rfl⟩,by rw [he _ hl,right]⟩
  rw [← eq,Set.ncard_image_of_injOn hi.injOn]

include q in
theorem gap [Fintype A] [Fintype B] (h : 2 ≤ s) : R.gap = D.gap := by
  rw [Rules.gap,Rules.gap,q.values 2 h,Fintype.card_congr q.e]

def carry (T : Table R V r) (room : 2*r ≤ s) : Table D V r where
  rep v := (T.rep v).map q.e
  short v := by simpa using T.short v
  zero := by simpa using (q.same _ _ ((T.short _).trans (by omega))
    (show (0 : Multiset A).card ≤ s from by simp)).mp T.zero
  plus x y := by
    have h : (T.rep x + T.rep y).card ≤ s := by
      rw [Multiset.card_add]
      have := T.short x
      have := T.short y
      omega
    simpa only [Multiset.map_add] using
      (q.same _ _ ((T.short _).trans (by omega)) h).mp (T.plus x y)
  unique x y e := T.unique x y ((q.same _ _ ((T.short _).trans (by omega))
    ((T.short _).trans (by omega))).mpr e)

theorem match_equiv (T : Table R V r) (room : 2*r ≤ s) (cap : 1+r ≤ s)
    (a b : A) (v : V) :
    T.Matches a b v ↔ (q.carry T room).Matches (q.e a) (q.e b) v := by
  have h : ({b} + T.rep v).card ≤ s := by
    rw [Multiset.card_add,Multiset.card_singleton]
    have := T.short v
    omega
  simpa only [Table.Matches,carry,Multiset.map_singleton,Multiset.map_add] using
    q.same {a} ({b} + T.rep v) (by simp; omega) h

theorem blocks (T : Table R V r) (room : 2*r ≤ s) (cap : 1+r ≤ s) (a b : A) :
    T.block a = T.block b ↔
      (q.carry T room).block (q.e a) = (q.carry T room).block (q.e b) := by
  have h (x y : A) :
      y ∈ T.block x ↔ q.e y ∈ (q.carry T room).block (q.e x) :=
    exists_congr (q.match_equiv T room cap x y)
  constructor
  · intro he
    ext z
    obtain ⟨i,rfl⟩ := q.e.surjective z
    rw [← h,← h,he]
  · intro he
    ext z
    rw [h,h,he]

variable [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

theorem price (T : Table R V r) (room : 2*r ≤ s) (cap : 1+r ≤ s) :
    T.price = (q.carry T room).price := by
  have e := Fintype.card_congr q.e
  have ht := (Law.uniform A).relabel (Law.uniform B) q.e (by simp [Law.uniform,e])
    (X := T.block) (Y := (q.carry T room).block) (q.blocks T room cap)
  rw [Table.price,Table.price,e,ht]

theorem minimum (T : Table R V r) (room : 2*r ≤ s) (cap : 1+r ≤ s)
    (h : T.Minimum) : (q.carry T room).Minimum := by
  intro U g f Z
  rw [← q.price _ room cap,q.symm.price Z room cap]
  exact h U _

theorem greatest (T : Table R V r) (room : 2*r ≤ s) (cap : 1+r ≤ s)
    (h : T.Greatest) : (q.carry T room).Greatest := by
  refine ⟨q.minimum T room cap h.1,?_⟩
  intro U g f Z hz u
  obtain ⟨v,hv⟩ := h.2 U _ (q.symm.minimum Z room cap hz) u
  have he := (q.same _ _ (((q.symm.carry Z room).short _).trans (by omega))
    ((T.short _).trans (by omega))).mp hv
  change D.same (((Z.rep u).map q.e.symm).map q.e) ((T.rep v).map q.e) at he
  rw [q.right] at he
  exact ⟨v,he⟩
end Iso

namespace Table
variable {T : Table R V r} {Z : Table R U r}

theorem coincide (h : T.Inside Z) (k : Z.Inside T) (room : 2*r ≤ s) :
    ∃! e : V ≃+ U, ∀ v, R.same (T.rep v) (Z.rep (e v)) := by
  choose f hf using h
  choose g hg using k
  have ht (v) : (T.rep v).card ≤ s := (T.short _).trans (by omega)
  have hz (u) : (Z.rep u).card ≤ s := (Z.short _).trans (by omega)
  have li (v) : g (f v) = v := (T.unique _ _
    (R.trans (ht _) (hz _) (ht _) (hf v) (hg _))).symm
  have ri (u) : f (g u) = u := (Z.unique _ _
    (R.trans (hz _) (ht _) (hz _) (hg u) (hf _))).symm
  have add (v w) : f (v+w) = f v+f w := by
    have hl : (T.rep v).card + (T.rep w).card ≤ s :=
      (Nat.add_le_add (T.short _) (T.short _)).trans (by omega)
    have hr : (Z.rep (f v)).card + (Z.rep (f w)).card ≤ s :=
      (Nat.add_le_add (Z.short _) (Z.short _)).trans (by omega)
    have hl' : (T.rep v + T.rep w).card ≤ s := by rw [Multiset.card_add]; exact hl
    have hr' : (Z.rep (f v) + Z.rep (f w)).card ≤ s := by rw [Multiset.card_add]; exact hr
    exact Z.unique _ _ (R.trans (hz _) (ht _) (hz _)
      (R.symm (ht _) (hz _) (hf _))
      (R.trans (ht _) hl' (hz _) (T.plus _ _)
        (R.trans hl' hr' (hz _) (R.add hl hr (hf v) (hf w))
          (R.symm (hz _) hr' (Z.plus _ _)))))
  let e : V ≃+ U := ⟨⟨f,g,li,ri⟩,add⟩
  refine ⟨e,hf,?_⟩
  intro a ha
  ext v
  exact Z.unique _ _ (R.trans (hz _) (ht _) (hz _)
    (R.symm (ht _) (hz _) (ha v)) (hf v))

theorem natural [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] [Finite U] [Finite V]
    (q : Iso R D) (Z : Table D U r) (ht : T.Greatest) (hz : Z.Greatest)
    (room : 2*r ≤ s) (cap : 1+r ≤ s) :
    ∃! e : V ≃+ U, ∀ v, D.same ((T.rep v).map q.e) (Z.rep (e v)) := by
  have h := q.greatest T room cap ht
  exact coincide (hz.2 _ _ h.1) (h.2 _ _ hz.1) room

end Table
end QIso.Words
