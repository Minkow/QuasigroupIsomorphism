import Quasigroup.AxisLetterEntry

/-! Recognize an actual matrix over an arbitrary field of positive characteristic as the insertion of a prime-field matrix. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.AxisLetter
open Matrix AxisFrame Cross
universe u v w
variable {I N J : Type} [Fintype I] [DecidableEq I] [Fintype N] [DecidableEq N]
    [Fintype J] [DecidableEq J] {K : Type v} [Field K]
    {l q p m a b r : ℕ} [Fact l.Prime] [CharP K l]
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 16800
set_option synthInstance.maxHeartbeats 220000

def extend (K : Type v) [Field K] (l : ℕ) [Fact l.Prime] [CharP K l] (e : I ↪ N) :
    SpecialLinearGroup I (ZMod l) →* SpecialLinearGroup N K :=
  (SpecialLinearGroup.map (ZMod.castHom (dvd_refl l) K)).comp (coord (ZMod l) e).push

theorem identify (e : I ↪ N) (x : SpecialLinearGroup I (ZMod l)) (g : SpecialLinearGroup N K)
    (supported : Inside (Set.range e) g)
    (sq : ∀ i j, g.val (e i) (e j) = ZMod.castHom (dvd_refl l) K (x.val i j)) :
    extend K l e x = g := by
  let f := ZMod.castHom (dvd_refl l) K
  let y := (coord (ZMod l) e).push x
  apply SpecialLinearGroup.ext
  intro i j
  change f (y.val i j) = g.val i j
  by_cases pos : i ∈ Set.range e ∧ j ∈ Set.range e
  · obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := pos
    unfold y
    rw [entry,sq]
  have a : off y i j = 0 := by_contra fun h => pos (inside e x _ _ h)
  have b : off g i j = 0 := by_contra fun h => pos (supported _ _ h)
  rw [off,sub_apply,sub_eq_zero] at a b
  rw [a,b]
  simp only [one_apply]
  split <;> simp

theorem enlarge (K : Type v) [Field K] [CharP K l] (v : I ↪ J) (e : J ↪ N)
    (x : SpecialLinearGroup I (ZMod l)) :
    extend K l e ((coord (ZMod l) v).push x) = extend K l (v.trans e) x := by
  rw [extend,extend,MonoidHom.comp_apply,MonoidHom.comp_apply,AxisFrame.compose]

theorem disjoint (K : Type v) [Field K] [CharP K l] {e : I ↪ N} {f : J ↪ N}
    (apart : ∀ i j, e i ≠ f j) (x : SpecialLinearGroup I (ZMod l)) (y : SpecialLinearGroup J (ZMod l)) :
    Commute (extend K l e x) (extend K l f y) :=
  (AxisFrame.disjoint apart x y).map (SpecialLinearGroup.map (ZMod.castHom (dvd_refl l) K))

end QIso.AxisLetter

