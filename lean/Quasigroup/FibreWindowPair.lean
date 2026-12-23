import Quasigroup.FibreWindowRoute

/-! The section used to line up two roots need not preserve their colors. Pull the target back by that very section, before going to the quotient. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreWindow
open Glue Glue.Active Gluing Equiv Short Schreier Finset
universe u
variable {I J H G : Type u} [Group H] [Group G] {π : H →* G}
    {p : ℕ} [Fact p.Prime] {E : I → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module (ZMod p) (E i)] {N : Kernel E π} {strip : J → Finset I}
    {L : Rows (ZMod p) E strip} (U : Laws N L) (S : Slots N p)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000

variable [DecidableEq I] (d : ℕ) (v w : Space L.D)
open Laws

variable [DecidableEq J] (i j : Index I d) (u : H) (b : π.range)

def matchesAt (q : S.Over i.val) :=
  U.onQuotient S i.val d q '' paint L d i.val v = paint L d i.val (U.affine u⁻¹ w)

theorem entry (a : j.val.image (S.back u) = i.val) :
    (grid U S d v w).edge i j b ↔
      ∃ q, matchesAt U S d v w i u q ∧ down S i.val q = (π.rangeRestrict u)⁻¹ * b := by
  have h : (grid U S d v w).edge i j b ↔
      ∃ x, π x = b.val ∧ j.val.image (S.back x) = i.val ∧
        U.position x '' marked L d i.val v = marked L d j.val w :=
    exists_congr fun _ => and_congr_left' Subtype.ext_iff
  have hi : i = pre S u j := Subtype.ext a.symm
  subst i
  rw [h]
  unfold matchesAt
  simp only [pre]
  rw [U.projected S j.val d u b.val v w]
  exact exists_congr fun q => and_comm.trans (and_congr_right' ⟨fun t => Subtype.ext t,
    fun t => congrArg Subtype.val t⟩)

omit [DecidableEq I] [DecidableEq J] in
theorem recenter {r s : H} {T : Subgroup H} (m : s ∈ coset r T) (x : H) :
    x ∈ coset r T ↔ s⁻¹*x ∈ T := by
  have t : r⁻¹*s ∈ T := m
  change r⁻¹*x ∈ T ↔ _
  constructor
  · intro a
    have h := T.mul_mem (T.inv_mem t) a
    rwa [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] at h
  intro a
  have h := T.mul_mem t a
  rwa [mul_assoc,mul_inv_cancel_left] at h

variable [Finite I] (P : Lift π) (T : List π.range) (r : π.range)

theorem selected (h : route S P T i r j = some u) :
    (b ∈ coset r (groupOf T) ∧ (grid U S d v w).edge i j b) ↔
    ∃ q, (q ∈ groupOf (keysAt S P T i) ∧ matchesAt U S d v w i u q) ∧
      down S i.val q = (π.rangeRestrict u)⁻¹ * b := by
  obtain ⟨m,a⟩ := found S P T i r j h
  rw [recenter m,entry U S d v w i j u b a]
  constructor
  · rintro ⟨k,q,e,t⟩
    exact ⟨q,⟨(keys_spec S P T i q).mpr (t.symm ▸ k),e⟩,t⟩
  rintro ⟨q,⟨k,e⟩,t⟩
  exact ⟨t ▸ (keys_spec S P T i q).mp k,q,e,t⟩

end QIso.FibreWindow

