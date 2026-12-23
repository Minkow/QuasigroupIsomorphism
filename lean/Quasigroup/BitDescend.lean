import Quasigroup.BitTable

/-! A bit-preserving quotient of an isotopy, followed by the ordinary
uncoloured quasigroup reduction. -/
namespace QIso.Binary
open Function
variable {V : Type*} [AddCommGroup V] [Module K V] [DecidableEq V] [Finite V]

/-- Once the two symbols above zero are distinguished as a set, products
alone recover every row pair, column pair and symbol pair. -/
theorem descend {f g : V → K} {r c s : Equiv.Perm (Label V)}
    (h : (table f).Isotopy (table g) r c s) (hz : ∀ b, (s (0,b)).1 = 0) :
    ∃ (A : V ≃ₗ[K] V) (t : V),
      (∀ x : Label V, (r x).1 = A x.1 + t) ∧
      (∀ x : Label V, (c x).1 = A x.1 + t) ∧
      (∀ x : Label V, (s x).1 = A x.1) := by
  have hp (x y : Label V) : (s (mul f x y)).1 = (r x).1 + (c y).1 :=
    congrArg Prod.fst (h x y)
  have he (x : V) (b d : K) : (r (x,b)).1 = (c (x,d)).1 := by
    rw [← pair, ← hp]
    simp [mul, op, hz]
  let a (x : V) := (c (x,0)).1
  have hc (x : Label V) : (c x).1 = a x.1 :=
    (he x.1 0 x.2).symm.trans (he _ _ 0)
  have hr (x : Label V) : (r x).1 = a x.1 := he _ _ 0
  let L (x : V) := a x + a 0
  have hs (x : Label V) : (s x).1 = L x.1 := by
    obtain ⟨y,rfl⟩ := (left_bij f (0,0)).2 x
    rw [hp, hr, hc]
    change a 0 + a y.1 = a (0+y.1) + a 0
    rw [zero_add, add_comm]
  have hm (x y : V) : L (x+y) = a x + a y := by
    have heq := hp (x,0) (y,0)
    rw [hr, hc, hs] at heq
    exact heq
  let A : V →+ V :=
    { toFun := L
      map_zero' := twice _
      map_add' := fun x y => by
        rw [hm]
        change a x + a y = (a x + a 0) + (a y + a 0)
        rw [add_add_add_comm, twice, add_zero] }
  have ho : Surjective A := by
    intro x
    obtain ⟨y,hy⟩ := s.surjective (x,0)
    exact ⟨y.1, (hs y).symm.trans (congrArg Prod.fst hy)⟩
  let e := LinearEquiv.ofBijective (A.toZModLinearMap 2)
    (show Bijective A from ⟨Finite.injective_iff_surjective.mpr ho, ho⟩)
  have ha (x : V) : a x = e x + a 0 := (repeatR (a x) (a 0)).symm
  exact ⟨e, a 0, fun x => (hr x).trans (ha _), fun x => (hc x).trans (ha _), hs⟩

omit [Finite V] [Module K V] in
theorem unit {f : V → K} (h : f 0 = 0) (x : Label V) : mul f (0,0) x = x := by
  simp [mul, op, twist, h]

/-- An isomorphism has no translation freedom. No assumption on g away
from zero is required. -/
theorem iso_descend {f g : V → K} (hf : f 0 = 0) (hg : g 0 = 0)
    (hn : ∃ x, f x ≠ 0) {e : Equiv.Perm (Label V)} (h : (table f).Iso (table g) e) :
    ∃ A : V ≃ₗ[K] V, (∀ x : Label V, (e x).1 = A x.1) ∧ Carries f g A := by
  have he : e (0,0) = (0,0) := Table.iso_unit h (unit hf)
    (fun y => (comm g y _).trans (unit hg y))
  have hs (x : Label V) : e (0, f x.1) = (0,g (e x).1) := by
    rw [← square, ← square g]
    exact h x x
  obtain ⟨x,hx⟩ := hn
  have h1 : f x = 1 := (two _).resolve_left hx
  have hbit (b : K) : e (0,b) = (0,b) := by
    rcases two b with rfl | rfl
    · exact he
    · have hw : e (0,1) = (0, g (e (x,0)).1) := by rw [← h1]; exact hs (x,0)
      rcases two (g (e (x,0)).1) with hz | hz
      · rw [hz, ← he] at hw
        exact (one_ne_zero (congrArg Prod.snd (e.injective hw))).elim
      · rw [hw, hz]
  obtain ⟨A,t,hr,_,_⟩ := descend (r := e) (c := e) (s := e) h
    (fun b => congrArg Prod.fst (hbit b))
  have ht : t = 0 := by
    have h0 := hr (0,0)
    rw [he] at h0
    simpa using h0.symm
  have hev (y : Label V) : (e y).1 = A y.1 := by rw [hr, ht, add_zero]
  refine ⟨A, hev, fun y => ?_⟩
  have hy := hs (y,0)
  rw [hbit, hev] at hy
  exact congrArg Prod.snd hy

theorem bit_equivalence {f g : V → K} (hf : f 0 = 0) (hg : g 0 = 0)
    (hn : ∃ x, f x ≠ 0) :
    (∃ e, (table f).Iso (table g) e) ↔ ∃ A, Carries f g A :=
  ⟨fun ⟨_,h⟩ => by obtain ⟨A,_,ha⟩ := iso_descend hf hg hn h; exact ⟨A,ha⟩,
   fun ⟨A,h⟩ => ⟨lift A, lift_iso h⟩⟩

end QIso.Binary
