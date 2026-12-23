import Quasigroup.TwoTables

/-! A genuine short-word isomorphism carries both tables at the
specified image of the source origin. An independently chosen target
maximizer plays no role in this assertion. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Words.Iso
open Finset
universe u v w
variable {A B V U : Type u} [AddCommGroup V] [AddCommGroup U]
    {P : Type v} {Q : Type w} {s r k p : ℕ}
    {R : Rules A s} {S : Rules B s}
    (q : Iso R S) {T : Table R V r} {Z : Table S U k} {f : V ≃+ U}

def Carries (T : Table R V r) (Z : Table S U k) (f : V ≃+ U) :=
  ∀ h, S.same ((T.rep h).map q.e) (Z.rep (f h))

theorem match_iff (src : 1+r ≤ s) (tgt : 1+k ≤ s) (ok : q.Carries T Z f) (x y : A) (h : V) :
    T.Matches x y h ↔ Z.Matches (q.e x) (q.e y) (f h) := by
  have a := T.short h
  have b := Z.short (f h)
  have e := q.same {x} ({y}+T.rep h) (by simp; omega) (by simp; omega)
  rw [Multiset.map_add,Multiset.map_singleton,Multiset.map_singleton] at e
  have t := S.add (x := {q.e y}) (y := {q.e y}) (by simp; omega) (by simp; omega)
    (S.refl _ (by simp; omega)) (ok h)
  have hx : ({q.e x} : Multiset B).card ≤ s := by simp; omega
  have h1 : ({q.e y}+(T.rep h).map q.e).card ≤ s := by simp; omega
  have h2 : ({q.e y}+Z.rep (f h)).card ≤ s := by simp; omega
  exact ⟨fun v => S.trans hx h1 h2 (e.mp v) t,
    fun v => e.mpr (S.trans hx h2 h1 v (S.symm h1 h2 t))⟩

variable (src : 1+r ≤ s) (tgt : 1+k ≤ s) (ok : q.Carries T Z f)
    (π : A → Option P) (σ : B → Option Q) (e : P ≃ Q)
    (names : ∀ a, (π a).map e = σ (q.e a))

include src tgt ok names
theorem atName (a : A) (d : P) (h : V) :
    T.At π a d h ↔ Z.At σ (q.e a) (e d) (f h) := by
  constructor
  · rintro ⟨x,m,t⟩
    exact ⟨q.e x,by rw [← names,m]; rfl,(q.match_iff src tgt ok x a h).mp t⟩
  rintro ⟨y,m,t⟩
  obtain ⟨x,rfl⟩ := q.e.surjective y
  rw [← names] at m
  obtain ⟨w,hw,eq⟩ := Option.map_eq_some_iff.mp m
  exact ⟨x,hw.trans (congrArg some (e.injective eq)),(q.match_iff src tgt ok x a h).mpr t⟩

theorem hit (a : A) (d : P) : T.Hit π a d ↔ Z.Hit σ (q.e a) (e d) := by
  unfold Table.Hit
  exact (Equiv.exists_congr f.toEquiv (q.atName src tgt ok π σ e names a d))

theorem marking (F : Alphabet R p) (L : Alphabet S p) (a : A) :
    (T.marking F src π a).Preserves (Z.marking L tgt σ (q.e a)) f.toEquiv := by
  have h := q.atName src tgt ok π σ e names a
  constructor
  · intro x
    exact Equiv.exists_congr e fun d => h d x
  intro x y
  exact Equiv.exists_congr e fun d => and_congr (h d x) (h d y)

theorem taken {I J : Type*} [DecidableEq J] {i : I ≃ J} {D : Finset I} {E : Finset J}
    {d : I → P} {b : J → Q} (active : D.image i = E) (pres : ∀ j, e (d j) = b (i j))
    (a : A) : (T.taken π D d a).image i = Z.taken σ E b (q.e a) := by
  ext j
  obtain ⟨x,rfl⟩ := i.surjective j
  simp only [Table.taken,mem_image,mem_filter,← active,Equiv.apply_eq_iff_eq]
  simp [← pres,q.hit src tgt ok π σ e names]

end QIso.Words.Iso
