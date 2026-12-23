import Quasigroup.ShortReference

/-!
# Presenting an observed group with repetitions

The addition law of a table of representatives makes the fibre of zero
a subgroup. Factoring it out produces an injective table. This works
in particular for the sum of two spaces with overlapping directions.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Entropy.Window
variable {G V U : Type*} [AddCommGroup G] [AddCommGroup V] [AddCommGroup U]
  {W : Window G} {s r : ℕ}

structure Presentation (W : Window G) (V : Type*) [AddCommGroup V] (r : ℕ) where
  rep : V → G
  short : ∀ x, W.size (rep x) ≤ r
  zero : W.view (rep 0) = W.view 0
  plus : ∀ x y, W.view (rep (x+y)) = W.view (rep x + rep y)
  cap : r ≤ W.radius

namespace Presentation
variable (P : W.Presentation V r)

theorem test (x y : V) :
    W.view (P.rep (x-y)) = W.view 0 ↔ W.view (P.rep x) = W.view (P.rep y) := by
  have h := W.translate (P.rep (x-y)) 0 (P.rep y) ((P.short _).trans P.cap)
    (W.zero.le.trans (Nat.zero_le _)) ((P.short _).trans P.cap)
  rw [← P.plus,sub_add_cancel,zero_add] at h
  exact h.symm

def kernel : AddSubgroup V where
  carrier := {x | W.view (P.rep x) = W.view 0}
  zero_mem' := P.zero
  add_mem' := by
    intro x y hx hy
    have h := W.merge ((P.short x).trans P.cap) (W.zero.le.trans (Nat.zero_le _))
      ((P.short y).trans P.cap) (W.zero.le.trans (Nat.zero_le _)) hx hy
    rw [zero_add] at h
    exact (P.plus x y).trans h
  neg_mem' := by
    intro x hx
    change W.view (P.rep (-x)) = W.view 0
    rw [← zero_sub,P.test,P.zero]
    exact Eq.symm hx

abbrev Group := V ⧸ P.kernel

def project : V →+ P.Group := QuotientAddGroup.mk' P.kernel

theorem onto : Function.Surjective P.project := QuotientAddGroup.mk'_surjective P.kernel

theorem equal (x y : V) :
    P.project x = P.project y ↔ W.view (P.rep x) = W.view (P.rep y) :=
  QuotientAddGroup.eq_iff_sub_mem.trans (P.test x y)

def lift (x : P.Group) := (P.onto x).choose

theorem right_inv (x : P.Group) : P.project (P.lift x) = x := (P.onto x).choose_spec

def actual : W.Space P.Group r where
  rep x := P.rep (P.lift x)
  short _ := P.short _
  zero := ((P.equal _ _).mp ((P.right_inv 0).trans (map_zero P.project).symm)).trans P.zero
  plus x y := by
    have h : P.project (P.lift (x+y)) = P.project (P.lift x + P.lift y) := by
      rw [map_add,right_inv,right_inv,right_inv]
    exact ((P.equal _ _).mp h).trans (P.plus _ _)
  unique := by
    intro x y h
    have e := (P.equal (P.lift x) (P.lift y)).mpr h
    rwa [right_inv,right_inv] at e

theorem lift_law (x : V) : W.view (P.actual.rep (P.project x)) = W.view (P.rep x) :=
  (P.equal _ _).mp (P.right_inv _)

end Presentation

namespace Space
variable (S : W.Space V r) (T : W.Space U s)

def code := Set.range (W.view ∘ S.rep)

theorem code_iff (z : G) : z ∈ S.code ↔ ∃ v, W.view (S.rep v) = z := Iff.rfl

theorem code_card : S.code.ncard = Nat.card V :=
  (Nat.card_congr (Equiv.ofInjective _ S.unique)).symm

theorem code_zero : W.view 0 ∈ S.code := ⟨0,S.zero⟩

theorem neg_eq (hr : r ≤ W.radius) (v : V) :
    W.view (S.rep (-v)) = W.view (-S.rep v) := by
  apply (W.translate _ _ (S.rep v) ((S.short _).trans hr)
    ((W.neg _).le.trans ((S.short _).trans hr)) ((S.short _).trans hr)).mp
  rw [← S.plus,neg_add_cancel,S.zero,neg_add_cancel]

/-- Pull back the observed values of a second space into the first. -/
def cut (hr : r ≤ W.radius) (hs : s ≤ W.radius) : AddSubgroup V where
  carrier := {v | W.view (S.rep v) ∈ T.code}
  zero_mem' := ⟨0,T.zero.trans S.zero.symm⟩
  add_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a+b,?_⟩
    simp only [Function.comp_apply,S.plus,T.plus]
    exact W.merge ((T.short _).trans hs) ((S.short _).trans hr)
      ((T.short _).trans hs) ((S.short _).trans hr) ha hb
  neg_mem' := by
    rintro x ⟨a,ha⟩
    refine ⟨-a,?_⟩
    simp only [Function.comp_apply,S.neg_eq hr,T.neg_eq hs]
    exact (W.negate ((T.short _).trans hs) ((S.short _).trans hr)).mpr ha

theorem cut_code (hr : r ≤ W.radius) (hs : s ≤ W.radius) :
    (S.restrict (S.cut T hr hs)).code = S.code ∩ T.code := by
  ext z
  constructor
  · rintro ⟨⟨x,h⟩,rfl⟩
    exact ⟨⟨x,rfl⟩,h⟩
  · rintro ⟨⟨x,rfl⟩,h⟩
    exact ⟨⟨x,h⟩,rfl⟩

def sumTable (cap : 2*r ≤ W.radius ∧ 2*s ≤ W.radius) : W.Presentation (V × U) (r+s) where
  rep x := S.rep x.1 + T.rep x.2
  short x := (W.add _ _).trans (Nat.add_le_add (S.short _) (T.short _))
  zero := by
    have h := W.merge ((S.short 0).trans (by omega)) (W.zero.le.trans (Nat.zero_le _))
      ((T.short 0).trans (by omega)) (W.zero.le.trans (Nat.zero_le _)) S.zero T.zero
    simpa only [zero_add] using h
  plus x y := by
    simp only [Prod.fst_add,Prod.snd_add]
    rw [add_add_add_comm (S.rep x.1)]
    exact W.merge ((S.short _).trans (by omega))
      ((W.add _ _).trans ((Nat.add_le_add (S.short _) (S.short _)).trans (by omega)))
      ((T.short _).trans (by omega))
      ((W.add _ _).trans ((Nat.add_le_add (T.short _) (T.short _)).trans (by omega)))
      (S.plus _ _) (T.plus _ _)
  cap := by omega

end Space
end QIso.Entropy.Window
