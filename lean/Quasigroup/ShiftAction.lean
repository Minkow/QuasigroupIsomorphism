import Quasigroup.ShiftModule
import Mathlib.GroupTheory.Perm.Basic

/-! Shifts indexed by source rows. We prove the graph test, quotient
equation, and the direction of multiplication of the actual corrections. -/
namespace QIso.Shifts
noncomputable section

structure Action (G I A R : Type*) [Group G] [AddCommGroup A] [AddCommGroup R] where
  perm : G →* Equiv.Perm I
  offset : G → I → R
  compose : ∀ g h i, offset (g*h) i = offset h i + offset g (perm h i)
  L : I → A →+ R
  transport : ∀ g, ∃ T : A → A, ∀ i a, L (perm g i) a = L i (T a)

namespace Action
variable {G I A R : Type*} [Group G] [AddCommGroup A] [AddCommGroup R] (P : Action G I A R)

def linear (g : G) (v : I → R) (i : I) := v (P.perm g⁻¹ i)
def move (g : G) (v : I → R) := P.linear g (v + P.offset g)
def error (b : I → R) (g : G) := P.move g b - b

theorem move_apply (g : G) (b : I → R) (i : I) :
    P.move g b (P.perm g i) = b i + P.offset g i := by
  simp [move,linear]

theorem move_mul (g h : G) (b : I → R) : P.move (g*h) b = P.move g (P.move h b) := by
  funext i
  obtain ⟨j,rfl⟩ := (P.perm (g*h)).surjective i
  rw [move_apply, P.compose,map_mul,Equiv.Perm.mul_apply,move_apply,move_apply,add_assoc]

theorem move_one (b : I → R) : P.move 1 b = b := by
  have ho (i : I) : P.offset 1 i = 0 := by
    have h := P.compose 1 1 i
    simp at h
    exact h
  funext i
  simp [move,linear,ho]

theorem move_diff (g : G) (b c : I → R) :
    P.move g b - P.move g c = P.linear g (b-c) := by
  funext i
  simp [move,linear]

theorem cocycle (b : I → R) (g h : G) :
    P.error b (g*h) = P.error b g + P.linear g (P.error b h) := by
  rw [error,move_mul,error,error,← move_diff]
  abel

theorem move_delta (g : G) (b : I → R) (e : Eight I) :
    delta (P.move g b) (mapEight (P.perm g) e) = delta b e + delta (P.offset g) e := by
  rw [← delta_pull]
  simp_rw [move_apply]
  exact delta_add _ _ _

def Graphs (b c : I → R) (g : G) := ∀ e : Eight I, delta P.L e = 0 → ∀ y : R,
  (y = delta b e ↔ y + delta (P.offset g) e = delta c (mapEight (P.perm g) e))

theorem graphs_iff (g : G) (b c : I → R) :
    P.Graphs b c g ↔ P.move g b - c ∈ compatible P.L := by
  constructor
  · intro h e he
    obtain ⟨T,hT⟩ := P.transport g⁻¹
    have hrel := relation_image P.L (P.perm g⁻¹) T hT he
    have h₁ := (h _ hrel _).mp rfl
    rw [← P.move_delta] at h₁
    have h₂ : mapEight (P.perm g) (mapEight (P.perm g⁻¹) e) = e := by
      simp [mapEight,mapFour]
    rw [h₂] at h₁
    rw [delta_sub,h₁,sub_self]
  · intro h e he y
    obtain ⟨T,hT⟩ := P.transport g
    have h₁ := h _ (relation_image P.L (P.perm g) T hT he)
    rw [delta_sub,sub_eq_zero,P.move_delta] at h₁
    rw [← h₁,add_left_inj]

theorem linear_compatible (g : G) {v : I → R} (hv : v ∈ compatible P.L) :
    P.linear g v ∈ compatible P.L := by
  obtain ⟨T,hT⟩ := P.transport g⁻¹
  exact compatible_image _ _ _ hT hv

theorem linear_image (g : G) {v : I → R} (hv : v ∈ (imageRows P.L).range) :
    P.linear g v ∈ (imageRows P.L).range := by
  obtain ⟨T,hT⟩ := P.transport g⁻¹
  exact image_stable _ _ _ hT hv

/-- The image of D in the ambient quotient by B₁ represents D/B₁
because rows_le proves B₁ ≤ D. -/
def project := QuotientAddGroup.mk' (imageRows P.L).range

theorem restore (g : G) (b c : I → R) :
    P.project (P.error b g) = P.project (c-b) ↔
    ∃ a, P.move g b + imageRows P.L a = c := by
  rw [eq_comm,← sub_eq_zero,← map_sub,error,sub_sub_sub_cancel_right]
  change QuotientAddGroup.mk' _ _ = 0 ↔ _
  rw [← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk']
  exact ⟨fun ⟨a,h⟩ => ⟨a, by rw [h]; abel⟩, fun ⟨a,h⟩ => ⟨a,by rw [← h]; abel⟩⟩

theorem correct (u : A → G) (hr : ∀ a, P.perm (u a) = 1)
    (ht : ∀ a, P.offset (u a) = imageRows P.L a) (a : A) (g : G) (b : I → R) :
    P.move (u a * g) b = P.move g b + imageRows P.L a := by
  rw [move_mul]
  funext i
  have h := P.move_apply (u a) (P.move g b) i
  rwa [hr,ht,Equiv.Perm.one_apply] at h

/-- Return the original representative on the left after the quotient
equation is solved for the pulled-back target. -/
theorem restore_original (u : A → G) (hr : ∀ a, P.perm (u a) = 1)
    (ht : ∀ a, P.offset (u a) = imageRows P.L a) (w g : G) (b c : I → R) :
    P.project (P.error b g) = P.project (P.move w⁻¹ c - b) ↔
    ∃ a, P.move (w * (u a * g)) b = c := by
  rw [restore]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,by rw [move_mul,P.correct u hr ht,ha,← move_mul,mul_inv_cancel,move_one]⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,by rw [← P.correct u hr ht,← ha,← move_mul,inv_mul_cancel_left]⟩

end Action
end
end QIso.Shifts
