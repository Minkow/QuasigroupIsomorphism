import Quasigroup.WeightedOrigin

/-! A unary table and a binary table recover exactly the induced
permutation of the occupied names, even for classes with many lifts. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso
universe u v w t

structure Marking (V : Type u) (P : Type v) where
  atName : P → V → Prop
  single : ∀ {p q h}, atName p h → atName q h → p = q

namespace Marking
variable {V : Type u} {P : Type v} {U : Type w} {Q : Type t}
    {M : Marking V P} {N : Marking U Q}

def flag (M : Marking V P) (h : V) := ∃ d, M.atName d h
def tie (M : Marking V P) (h k : V) := ∃ d, M.atName d h ∧ M.atName d k
abbrev Names (M : Marking V P) := {d : P // ∃ h, M.atName d h}

structure Preserves (M : Marking V P) (N : Marking U Q) (e : V ≃ U) : Prop where
  unary : ∀ h, M.flag h ↔ N.flag (e h)
  binary : ∀ h k, M.tie h k ↔ N.tie (e h) (e k)

namespace Preserves
variable {e : V ≃ U} (ok : M.Preserves N e)

include ok

theorem symm : N.Preserves M e.symm := by
  constructor
  · intro h
    simpa only [Equiv.apply_symm_apply] using (ok.unary (e.symm h)).symm
  intro h k
  simpa only [Equiv.apply_symm_apply] using (ok.binary (e.symm h) (e.symm k)).symm

theorem lift (d : M.Names) : ∃ q : N.Names, ∀ h, M.atName d.val h → N.atName q.val (e h) := by
  obtain ⟨h,a⟩ := d.property
  obtain ⟨p,b⟩ := (ok.unary h).mp ⟨_,a⟩
  refine ⟨⟨p,_,b⟩,fun k hk => ?_⟩
  obtain ⟨q,x,y⟩ := (ok.binary h k).mp ⟨d.val,a,hk⟩
  exact N.single x b ▸ y

theorem transport :
    ∃! f : M.Names ≃ N.Names, ∀ d : M.Names, ∀ h, M.atName d.val h ↔ N.atName (f d).val (e h) := by
  choose f hf using ok.lift
  choose g hg using ok.symm.lift
  have li (d : M.Names) : g (f d) = d := by
    obtain ⟨h,a⟩ := d.property
    have b := hg _ _ (hf d h a)
    rw [Equiv.symm_apply_apply] at b
    exact Subtype.ext (M.single b a)
  have ri (q : N.Names) : f (g q) = q := by
    obtain ⟨h,a⟩ := q.property
    have b := hf _ _ (hg q h a)
    rw [Equiv.apply_symm_apply] at b
    exact Subtype.ext (N.single b a)
  refine ⟨⟨f,g,li,ri⟩,fun d h => ⟨hf d h,fun a => ?_⟩,?_⟩
  · have t := hg (f d) (e h) a
    rwa [li,Equiv.symm_apply_apply] at t
  intro u hu
  ext d
  obtain ⟨h,a⟩ := d.property
  exact N.single ((hu d h).mp a) (hf d h a)

end Preserves

theorem verify {e : V ≃ U} {f : M.Names ≃ N.Names}
    (ok : ∀ d : M.Names, ∀ h, M.atName d.val h ↔ N.atName (f d).val (e h)) :
    M.Preserves N e := by
  constructor
  · intro h
    constructor
    · rintro ⟨d,a⟩
      exact ⟨_,(ok ⟨d,h,a⟩ h).mp a⟩
    rintro ⟨q,b⟩
    obtain ⟨d,hd⟩ := f.surjective ⟨q,e h,b⟩
    exact ⟨_,(ok d h).mpr (by rw [hd]; exact b)⟩
  intro h k
  constructor
  · rintro ⟨d,a,b⟩
    exact ⟨_,(ok ⟨d,h,a⟩ h).mp a,(ok ⟨d,h,a⟩ k).mp b⟩
  rintro ⟨q,a,b⟩
  obtain ⟨d,hd⟩ := f.surjective ⟨q,e h,a⟩
  exact ⟨_,(ok d h).mpr (by rw [hd]; exact a),(ok d k).mpr (by rw [hd]; exact b)⟩

end Marking

namespace Words
variable {A V : Type u} {P : Type v} [AddCommGroup V] {s r p : ℕ} {R : Rules A s}
    (T : Table R V r)

theorem Table.at_unique (F : Alphabet R p) (cap : 1+r ≤ s)
    (π : A → Option P) (v : A) {d e : P} {h : V} (a : T.At π v d h) (b : T.At π v e h) :
    d = e := by
  obtain ⟨x,hx,m⟩ := a
  obtain ⟨y,hy,n⟩ := b
  have l : ({v} + T.rep h).card ≤ s := by
    rw [Multiset.card_add,Multiset.card_singleton]
    exact (Nat.add_le_add_left (T.short h) _).trans cap
  have z := F.distinct x y (R.trans (by simp; omega) l (by simp; omega) m
    (R.symm (by simp; omega) l n))
  exact Option.some.inj (hx.symm.trans ((congrArg π z).trans hy))

def Table.marking (F : Alphabet R p) (cap : 1+r ≤ s) (π : A → Option P) (v : A) :
    Marking V P where
  atName := T.At π v
  single := T.at_unique F cap π v

end Words
end QIso
