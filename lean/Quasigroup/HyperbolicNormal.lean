import Quasigroup.HyperbolicSpread
import Quasigroup.CrossLinearGap

/-! One Levi copy normally generates the full elementary group. For two target directions on the same side a single bracket with a mixed root suffices. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}
variable {P : Subgroup (Aut I K)} {d : Bool}

def stableAt (P : Subgroup (Aut I K)) (s : Shape K) :=
  ∀ g ∈ elementaryGroup s I, ∀ h ∈ P, g*h*g⁻¹ ∈ P

theorem stable_same (m : Carries s P 1) (t : stableAt P s) (r : 4 < Fintype.card I)
    (tx : Faces d x) (ty : Faces d y) : (tx.flat ty s).aut ∈ P := by
  obtain ⟨a,b,ta,tb,p,_,n⟩ := facing s d [x,y] (by simpa using r)
  exact m.step ta tb tx ty p (symm (n x (by simp))) (symm (n y (by simp)))
    (fun o f => t _ (Flat.basic _) _ (m.base o f))

theorem stable_whole (m : Carries s P 1) (t : stableAt P s) (r : 4 < Fintype.card I) :
    elementaryGroup s I ≤ P := by
  refine Known.generates ?_ Split.empty (by simpa using r)
  intro x y _ _ hx hy f
  rcases hx with a|a <;> rcases hy with b|b
  · exact stable_same (d := true) m t r (x := x) (y := y) a b
  · exact m.base (.inl ⟨a,b⟩) f
  · exact m.base (.inr ⟨a,b⟩) f
  exact stable_same (d := false) m t r (x := x) (y := y) a b

variable [DecidableEq I]

def embedded (s : Shape K) (I : Type v) [Fintype I] [DecidableEq I] :=
  (levi (I := I) s).codRestrict (elementaryGroup s I) (levi_mem s)

theorem normal (s : Shape K) (r : 4 < Fintype.card I) :
    Cross.GeneratesNormally (embedded s I) := by
  intro H n inc
  let E := elementaryGroup s I
  let T := H.map E.subtype
  have st : stableAt T s := by
    rintro g m _ ⟨y,l,rfl⟩
    let x : E := ⟨g,m⟩
    exact ⟨_,n.conj_mem y l x,rfl⟩
  have k : Carries s T 1 := by
    apply carries
    rintro _ ⟨L,rfl⟩
    rw [copy_apply,one_mul,inv_one,mul_one]
    exact ⟨embedded s I L,inc ⟨L,rfl⟩,rfl⟩
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨y,l,e⟩ := stable_whole k st r x.property
  exact (show y = x from Subtype.ext e) ▸ l

end QIso.Hyperbolic

