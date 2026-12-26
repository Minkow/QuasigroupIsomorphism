import Supplement.LinearQuotient.Central
import Supplement.Primitive.Degree
import Supplement.Recognition.Present

/-!
# Excluding the smallest linear actions

Use the determinant-one group before identifying it with the
derived group of GL. This avoids any perfection hypothesis in
the argument excluding dimension two over fields of order 2 or 3.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Subgroup Recognition Module
open _root_.Matrix (SpecialLinearGroup)
universe v
variable {K V T : Type v} [Field K] [AddCommGroup V] [Module K V] [Group T]

abbrev DetOne (K V : Type v) [Field K] [AddCommGroup V] [Module K V] :=
  (LinearEquiv.det.ker : Subgroup (V ≃ₗ[K] V))

theorem det_separates [Finite K] : Separates (DetOne K V) := by
  intro x nx y n
  obtain ⟨f,t,h⟩ := functional n
  have l := t x (Submodule.mem_span_singleton_self _)
  obtain ⟨p,hp⟩ := CharP.exists K
  letI := hp
  letI := Fintype.ofFinite K
  obtain ⟨_,prime,_⟩ := FiniteField.card K p
  letI : Fact p.Prime := ⟨prime⟩
  refine ⟨_,det_shear p x f l,?_,?_⟩
  · change x + f x • x = x
    rw [l,zero_smul,add_zero]
  change y + f y • x ≠ y
  rw [h,one_smul]
  exact fun e => nx (add_eq_left.mp e)

theorem faithful_lines {J : Subgroup (V ≃ₗ[K] V)} (s : Separates J)
    (e : (J ⧸ center J) ≃* T) :
    Function.Injective ((centralCover s e).act (P := fun _ => True) (fun _ _ _ => trivial)) := by
  let C := centralCover s e
  let l : Admits J (fun _ => True) := fun _ _ _ => trivial
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply eq_bot_iff.mpr
  intro g m
  obtain ⟨g,rfl⟩ := C.onto g
  have a : C.act l (C.π g) = 1 := MonoidHom.mem_ker.mp m
  have b : g ∈ center J := by
    apply (s.center_iff_scalar g).mpr
    apply scalar_of_lines K g.val.toLinearMap.toAddMonoidHom (fun c x => map_smul g.val c x)
    intro x
    change ∃ c : K, g.val x = c • x
    by_cases n : x = 0
    · exact ⟨0,by rw [n,map_zero,smul_zero]⟩
    let X : OrdinaryPoint K V := Point.ofVec K n trivial
    have t := C.act_mem l g (X := X) (Point.ofVec_mem K n trivial)
    rw [a,Equiv.Perm.one_apply] at t
    obtain ⟨c,h⟩ := Submodule.mem_span_singleton.mp t
    exact ⟨c,h.symm⟩
  change e (QuotientGroup.mk g) = 1
  rw [(QuotientGroup.eq_one_iff _).mpr b,map_one]

theorem SL.degree [Finite K] [Finite V] [IsSimpleGroup T] (na : Diagonal.Nonabelian T)
    (e : (DetOne K V ⧸ center (DetOne K V)) ≃* T) :
    5 ≤ Nat.card (OrdinaryPoint K V) :=
  Primitive.degree na _ (faithful_lines det_separates e)

end QIso.Supplement
