import Quasigroup.SmallCharts

/-! Local consequences of the chart axioms. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Geometry
open Finset Term
universe u
variable {A : Type u} [DecidableEq A] [Zero A] [InvolutiveNeg A]

namespace Chart
variable {R : Rank (Term A)} {plus : A → A → A → Prop} {S : Finset A}
    (C : Chart R plus S) {x y z : Term A}

theorem agree (hx : Uses S x) (hy : Uses S y) (eq : value C.f x = value C.f y)
    (D : Finset (Term A)) : R.r (insert x D) = R.r (insert y D) := by
  have a := C.span x {y} hx (by simpa using hy)
    (fun M h => eq.symm ▸ h y (mem_singleton_self _))
  have b := C.span y {x} hy (by simpa using hx)
    (fun M h => eq ▸ h x (mem_singleton_self _))
  simpa using Rank.Has.alternate (S := ∅) a b D

theorem combine (hx : Uses S x) (hy : Uses S y) (hz : Uses S z)
    (eq : value C.f x + value C.f y = value C.f z) :
    R.Has {x,y} z ∧ R.Has {x,z} y := by
  constructor
  · apply C.span _ _ hz (by simpa using And.intro hx hy)
    intro M h
    rw [← eq]
    exact M.add_mem (h _ (by simp : x ∈ ({x,y} : Finset (Term A)))) (h y (by simp))
  · apply C.span _ _ hy (by simpa using And.intro hx hz)
    intro M h
    have he : value C.f y = value C.f z - value C.f x := by rw [← eq]; abel
    rw [he]
    exact M.sub_mem (h z (by simp)) (h x (by simp))

end Chart

namespace Atlas
variable (P : Atlas A)

theorem recover (a b v : A) :
    P.R.Has {edge a b v, atom b, atom v} (atom a) ∧
    P.R.Has {edge a b v, atom a, atom v} (atom b) := by
  let D := ({a,b,v} : Finset A)
  let C := P.get D (card_le_three.trans (by decide))
  constructor
  · apply C.span _ _ (by simp [Uses,D]) (by simp [Uses,D])
    intro M h
    have e : C.f a = C.f b+C.f v-value C.f (edge a b v) := by simp only [value]; abel
    change C.f a ∈ M
    rw [e]
    exact M.sub_mem (M.add_mem (h (atom b) (by simp)) (h (atom v) (by simp)))
      (h (edge a b v) (by simp))
  · apply C.span _ _ (by simp [Uses,D]) (by simp [Uses,D])
    intro M h
    have e : C.f b = value C.f (edge a b v) + C.f a - C.f v := by simp only [value]; abel
    change C.f b ∈ M
    rw [e]
    exact M.sub_mem (M.add_mem (h (edge a b v) (by simp)) (h (atom a) (by simp)))
      (h (atom v) (by simp))

omit [Zero A] [InvolutiveNeg A] in
theorem five (a b c v w : A) : ({a,b,c,v,w} : Finset A).card ≤ 6 := by
  have h₁ := card_insert_le a ({b,c,v,w} : Finset A)
  have h₂ := card_insert_le b ({c,v,w} : Finset A)
  have h₃ : ({c,v,w} : Finset A).card ≤ 3 := card_le_three
  omega

theorem combine (a b c v w : A) :
    P.R.Has {edge a b v, edge b c w} (pair a c v w) ∧
    P.R.Has {edge a b v, pair a c v w} (edge b c w) := by
  let C := P.get _ (five a b c v w)
  apply C.combine (by simp [Uses]) (by simp [Uses]) (by simp [Uses])
  simp only [value]
  abel

theorem permute_pair (a c v w : A) (D : Finset (Term A)) :
    P.R.r (insert (pair a c v w) D) = P.R.r (insert (pair a c w v) D) := by
  let C := P.get _ (five a c v w 0)
  apply C.agree (by simp [Uses]) (by simp [Uses]) _ D
  simp only [value,add_comm (C.f v) (C.f w)]

theorem zero_pair (a c v : A) (D : Finset (Term A)) :
    P.R.r (insert (pair a c v 0) D) = P.R.r (insert (edge a c v) D) := by
  let C := P.get _ (five a c v 0 0)
  apply C.agree (by simp [Uses]) (by simp [Uses]) _ D
  simp [value,C.zero]

theorem add_pair (a c v w t : A) (h : P.plus v w t) (D : Finset (Term A)) :
    P.R.r (insert (pair a c v w) D) = P.R.r (insert (edge a c t) D) := by
  let C := P.get _ (five a c v w t)
  apply C.agree (by simp [Uses]) (by simp [Uses]) _ D
  simp only [value,C.sum v (by simp) w (by simp) t (by simp) h]

theorem edge_null (a v : A) : P.R.r {edge a a v} = 0 ↔ v = 0 := by
  let C := P.get _ (five a a v 0 0)
  rw [C.null _ (by simp [Uses]),value,sub_self,zero_add,← C.zero]
  exact ⟨fun e => C.inj (by simp) (by simp) e,fun e => congrArg C.f e⟩

theorem pair_null (a v w : A) : P.R.r {pair a a v (-w)} = 0 ↔ v = w := by
  let C := P.get _ (five a v w (-w) 0)
  rw [C.null _ (by simp [Uses]),value,sub_self,zero_add,C.neg w (by simp) (by simp),
    ← sub_eq_add_neg,sub_eq_zero]
  exact ⟨fun e => C.inj (by simp) (by simp) e,fun e => congrArg C.f e⟩

theorem zero_has (S : Finset A) : P.points.Has S 0 := by
  have h : P.R.r {atom 0} = 0 := by
    let C := P.get {0} (by simp)
    exact (C.null (atom 0) (by simp [Uses])).mpr C.zero
  have eq : P.R.Has ∅ (atom 0) := by simpa [Rank.Has] using h
  change P.R.r (image atom (insert 0 S)) = _
  rw [image_insert]
  exact eq.up (empty_subset _)

end Atlas
end QIso.Geometry
