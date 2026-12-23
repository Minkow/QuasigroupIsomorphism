import Quasigroup.EndpointRows

/-! One fixed base fiber. The preimage on full lifts agrees with
the pair projection on the actual simple factors, even on a loop. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active.Extension
open Subgroup Diagonal Equiv
universe u v w t s r
variable {I : Type u} {T : I → Type v} [∀ i, Group (T i)]
    {G : Type t} [Group G] {H : Type s} [Group H]
    {π : H →* G} (D : Extension T π)

open Consistency
variable {J : Type w} {U : J → Type r} [∀ j, Group (U j)]
    (B : Tests π J) (P : Diagonal.Rows T U) (g : H)

def Describes := ∀ j x, B.ok (g*D.shift x) j ↔
    ∃ t : U j, ∀ i, P.shift j i * P.π j i t = x i

variable {D B P g} (cover : D.Describes B P g)
include cover

theorem Describes.all (x : ∀ i, T i) :
    (∀ j, B.ok (g*D.shift x) j) ↔ P.rowOK x := forall_congr' (fun j => cover j x)

theorem Describes.pair (i k : I) (x y : ∀ i, T i) :
    D.relation B g i k (g*D.shift x) (g*D.shift y) ↔ P.initial i k (x i) (y k) := by
  constructor
  · intro h j
    obtain ⟨l,hl,ok,e,f⟩ := h.2.2 j
    obtain ⟨z,rfl⟩ := (D.adjust g l).mp hl.symm
    obtain ⟨t,ht⟩ := (cover j z).mp ok
    exact ⟨t,(ht i).trans ((D.same_iff _ _ _ _).mp e),
      (ht k).trans ((D.same_iff _ _ _ _).mp f)⟩
  intro h
  refine ⟨by rw [map_mul,D.projected,mul_one],by rw [map_mul,D.projected,mul_one],?_⟩
  intro j
  obtain ⟨t,ht,hm⟩ := h j
  let z := fun m => P.shift j m * P.π j m t
  exact ⟨g*D.shift z,by rw [map_mul,D.projected,mul_one],
    (cover j z).mpr ⟨t,fun _ => rfl⟩,(D.same_iff _ _ z x).mpr ht,(D.same_iff _ _ z y).mpr hm⟩

theorem Describes.round (n : ℕ) (i k : I) (x y : ∀ i, T i) :
    stage (D.relation B g) n i k (g*D.shift x) (g*D.shift y) ↔
      stage P.initial n i k (x i) (y k) := by
  induction n generalizing i k x y with
  | zero => exact cover.pair i k x y
  | succ n ih =>
    simp only [stage,refinePairs]
    rw [ih]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h j
      obtain ⟨l,e,f⟩ := h j
      obtain ⟨z,rfl⟩ := (D.adjust g l).mp (D.base_at B e).2
      exact ⟨z j,(ih _ _ _ _).mp e,(ih _ _ _ _).mp f⟩
    intro h j
    obtain ⟨t,e,f⟩ := h j
    obtain ⟨z,hz⟩ := eval_surj T j t
    change z j = t at hz
    subst t
    exact ⟨_,(ih i j x z).mpr e,(ih j k z y).mpr f⟩

end QIso.Glue.Active.Extension
