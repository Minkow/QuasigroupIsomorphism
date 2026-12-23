import Quasigroup.AtPosition
import Quasigroup.TripleRule

/-! All representatives of an endpoint are interchangeable. We
work with preimages of marked quotients to prove the coset property,
including for a comparison between different tables. -/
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

structure Tests (π : H →* G) (J : Type w) where
  perm : H →* Perm J
  base : ∀ {g h}, π g = π h → perm g = perm h
  ok : H → J → Prop
  merge : ∀ p q r l j, perm q l = perm r j → ok p l → ok q l → ok r j → ok (p*q⁻¹*r) j

variable {J : Type w} (B : Tests π J)

def relation : Consistency.Family I H H := fun g i j a b =>
  π g = π a ∧ π g = π b ∧ ∀ l, ∃ h, π h = π g ∧ B.ok h l ∧ D.same i h a ∧ D.same j h b

theorem base_at {g a b : H} {i j : I} {n : ℕ} (ok : stage (D.relation B g) n i j a b) :
    π g = π a ∧ π g = π b :=
  let h := stage_le _ n _ _ _ _ ok
  ⟨h.1,h.2.1⟩

variable [Fintype I] [∀ i, IsSimpleGroup (T i)] (na : ∀ i, Nonabelian (T i))

theorem three {p q r a b c : H} {k i : I} (u : D.move na q k = D.move na r i)
    (hp : D.same k p a) (hq : D.same k q b) (hr : D.same i r c) :
    D.same i (p*q⁻¹*r) (a*b⁻¹*c) := by
  have inv := D.same_inv na hq
  rw [u] at inv
  have v := D.same_mul na hr inv
  rw [mul_assoc,mul_assoc]
  apply D.same_mul na v
  rw [map_mul,Perm.mul_apply,map_inv,← u,Perm.inv_apply_self]
  exact hp

def onPositions : MulAction H I := MulAction.compHom I (D.move na)

theorem ternary : letI := D.onPositions na
    Ternary (D.relation B) := by
  letI := D.onPositions na
  intro p q r i j k l a b c d e f u v h₁ h₂ h₃
  change D.move na q k = D.move na r i at u
  change D.move na q l = D.move na r j at v
  refine ⟨by rw [map_mul,map_mul,map_inv,h₁.1,h₂.1,h₃.1,map_mul,map_mul,map_inv],
    by rw [map_mul,map_mul,map_inv,h₁.2.1,h₂.2.1,h₃.2.1,map_mul,map_mul,map_inv],?_⟩
  intro x
  let m := (B.perm q).symm (B.perm r x)
  obtain ⟨z,hz,tz,za,zb⟩ := h₁.2.2 m
  obtain ⟨w,hw,tw,wc,wd⟩ := h₂.2.2 m
  obtain ⟨y,hy,ty,ye,yf⟩ := h₃.2.2 x
  refine ⟨z*w⁻¹*y,by rw [map_mul,map_mul,map_inv,hz,hw,hy,map_mul,map_mul,map_inv],
    B.merge _ _ _ m x ?_ tz tw ty,D.three na ?_ za wc ye,D.three na ?_ zb wd yf⟩
  · rw [B.base hw,B.base hy]
    exact (B.perm q).apply_symm_apply _
  · rwa [D.move_base na hw,D.move_base na hy]
  · rwa [D.move_base na hw,D.move_base na hy]

end QIso.Glue.Active.Extension
