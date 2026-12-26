import Supplement.Recognition.Singular

/-!
# The exceptional fixed hyperplane

If the fixed space contains its perpendicular and the latter has no
nonzero singular vector, the marking is injective on the perpendicular.
Every nonidentity element is then the same symmetry. This argument
keeps the characteristic-two case.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Polar Isometry
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {T : Subgroup (V ≃ₗ[K] V)} {N : Subgroup T} {O : Model K V}
  (s : T ≤ fullGroup O)

include s in
theorem displacement {g : T} (m : g ∈ N) (x : V) :
    g.val x - x ∈ perp O.B (Recognition.fixed N) :=
  fun y hy => Isometry.fixed (s g.property) x y (hy g m)

theorem moved {g : T} (n : g ≠ 1) : ∃ x, g.val x ≠ x := by
  by_contra! h
  exact n (Subtype.ext (LinearEquiv.ext h))

section
variable {L : Submodule K V}
  (sub : perp O.B L ≤ L) (none : singularPart O L = ⊥)
include sub none

theorem q_injective {x y : V} (a : x ∈ perp O.B L) (b : y ∈ perp O.B L)
    (h : O.q x = O.q y) : x = y := by
  have m := (perp O.B L).sub_mem a b
  have e := q_orth O ((mem_perp _ _).mp m y (sub b))
  rw [sub_add_cancel,h,eq_comm,add_eq_right] at e
  have n : x-y ∈ singularPart O L := ⟨sub m,m,e⟩
  rwa [none,mem_bot,sub_eq_zero] at n

theorem common_direction [Finite K] {x y : V} (a : x ∈ perp O.B L)
    (b : y ∈ perp O.B L) (nz : y ≠ 0) : ∃ c : K, x = c • y := by
  have inj : Function.Injective (fun c : K => O.q (c • y)) :=
    fun c d t => smul_left_injective K nz (q_injective sub none
      ((perp O.B L).smul_mem c b) ((perp O.B L).smul_mem d b) t)
  obtain ⟨c,t⟩ := Finite.surjective_of_injective inj (O.q x)
  exact ⟨c,q_injective sub none a ((perp O.B L).smul_mem c b) t.symm⟩

end

variable (sub : perp O.B (Recognition.fixed N) ≤ Recognition.fixed N)
  (none : singularPart O (Recognition.fixed N) = ⊥)
include s sub none

theorem moved_norm {g : T} (m : g ∈ N) {x : V} (n : g.val x ≠ x) :
    O.q (g.val x-x) ≠ 0 ∧ O.B x (g.val x-x) ≠ 0 := by
  have nz : O.q (g.val x-x) ≠ 0 := fun e => sub_ne_zero.mpr n
    (q_injective sub none (displacement s m x) (zero_mem _) (e.trans (q_origin O).symm))
  refine ⟨nz,fun h => nz ?_⟩
  have t := q_orth O h
  rw [add_sub_cancel,(s g.property).2,eq_comm,add_eq_left] at t
  exact t

theorem common_movement [Finite K] {g h : T} (m : g ∈ N) (l : h ∈ N)
    (nh : h ≠ 1) {x : V} (a : g.val x ≠ x) : h.val x ≠ x := by
  intro e
  obtain ⟨y,b⟩ := moved nh
  obtain ⟨c,t⟩ := common_direction sub none (displacement s m x)
    (displacement s l y) (sub_ne_zero.mpr b)
  apply (moved_norm s sub none m a).2
  have z : O.B (h.val y-y) x = 0 := Isometry.fixed (s h.property) y x e
  rw [t,O.B.scale,O.B.flip_zero z,mul_zero]

theorem same_image [Finite K] {g h : T} (m : g ∈ N) (l : h ∈ N)
    {x : V} (a : g.val x ≠ x) (b : h.val x ≠ x) : g.val x = h.val x := by
  let y := g.val x - x
  obtain ⟨c,t⟩ := common_direction sub none (displacement s l x)
    (displacement s m x) (sub_ne_zero.mpr a)
  have z : c ≠ 0 := fun e => sub_ne_zero.mpr b (t.trans (by rw [e,zero_smul]))
  have nq := (moved_norm s sub none m a).1
  cases e : O.marked with
  | false => exact (nq (by rw [(O.plain e).1]; rfl)).elim
  | true =>
    have u := (O.extra e).2.2 x y
    have v := (O.extra e).2.2 x (h.val x-x)
    rw [show x+y = g.val x from add_sub_cancel _ _,(s g.property).2] at u
    rw [add_sub_cancel,(s h.property).2,t,q_scale,O.B.scale] at v
    change O.q x = O.q x + c*c*O.q y + c*O.B x y at v
    have k : c*(c-1)*O.q y = 0 := by linear_combination c*u - v
    have one : c = 1 := sub_eq_zero.mp ((mul_eq_zero.mp
      ((mul_eq_zero.mp k).resolve_right nq)).resolve_left z)
    rw [one,one_smul] at t
    exact (sub_left_inj.mp t).symm

theorem symmetry_bound [Finite K] : Nat.card N ≤ 2 := by
  have eq (g h : N) (ng : g ≠ 1) (nh : h ≠ 1) : g = h := by
    apply Subtype.ext
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    have a : g.val ≠ 1 := fun t => ng (Subtype.ext t)
    have b : h.val ≠ 1 := fun t => nh (Subtype.ext t)
    by_cases k : g.val.val x = x
    · rw [k]
      exact (by_contra fun ne => common_movement s sub none h.property g.property a (Ne.symm ne) k)
    exact same_image s sub none g.property h.property k
      (common_movement s sub none g.property h.property b k)
  let f (g : N) := decide (g = 1)
  have inj : Function.Injective f := by
    intro g h r
    by_cases a : g = 1
    · rw [a]
      symm
      simpa [f,a] using r
    by_cases b : h = 1
    · simp [f,a,b] at r
    exact eq g h a b
  simpa using Nat.card_le_card_of_injective f inj

end QIso.Supplement.Recognition
