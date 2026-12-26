import Supplement.Realization.Lift
import Supplement.Recognition.Incidence

/-!
# Equivariance preserves ordinary projective lines

The pointwise stabilizer of two points acts transitively off their
join. Two planes cannot cover all directions, even when the
directions in one plane have been relabelled by a bijection.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Realization
open Module Submodule Polar Isometry Recognition
universe u v
variable {K V W : Type v} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

theorem Joined.vector {P : V → Prop} {X Y Z : Point K P} :
    Joined X Y Z ↔ Z.vec ∈ plane K X.vec Y.vec :=
  joined_iff X.nz Y.nz Z.nz X.mem Y.mem Z.mem

theorem Joined.action {G : Type u} [Group G] {H : Subgroup (V ≃ₗ[K] V)}
    (C : Cover H G) {P : V → Prop} (s : Admits H P) {X Y Z : Point K P}
    (h : Joined X Y Z) (g : G) :
    Joined (C.act s g X) (C.act s g Y) (C.act s g Z) := by
  obtain ⟨g,rfl⟩ := C.onto g
  obtain ⟨a,b,e⟩ := coords (Joined.vector.mp h)
  have t := (C.act s (C.π g) Z).span_of_mem (g.val.map_ne_zero_iff.mpr Z.nz)
    (C.act_mem s g Z.mem)
  rw [Joined,t,span_singleton_le_iff_mem,←e,map_add,map_smul,map_smul]
  exact Submodule.mem_sup.mpr ⟨_,Submodule.smul_mem _ a (C.act_mem s g X.mem),
    _,Submodule.smul_mem _ b (C.act_mem s g Y.mem),rfl⟩

variable [Finite K] [Finite V] [Finite W] (hi : 35 < finrank K V)
  {e : OrdinaryPoint K V ≃ OrdinaryPoint K W}

theorem short_bound {q a b n : ℕ} (h : 1 < q) (u : a ≤ 2) (t : b ≤ 2) (k : 35 < n) :
    q^a + q^b * q < q^n := by
  have r := Nat.pow_le_pow_right (Nat.zero_lt_of_lt h) (show a ≤ 3 by omega)
  have s : q^b * q ≤ q^3 := by
    rw [←pow_succ]
    exact Nat.pow_le_pow_right (Nat.zero_lt_of_lt h) (by omega)
  calc
    _ ≤ q^3 + q^3 := Nat.add_le_add r s
    _ = 2 * q^3 := (two_mul _).symm
    _ ≤ q * q^3 := Nat.mul_le_mul_right _ h
    _ = q^4 := (pow_succ' q 3).symm
    _ < _ := Nat.pow_lt_pow_right h (by omega)

include hi in
theorem simultaneous_outside (e : OrdinaryPoint K V ≃ OrdinaryPoint K W)
    {U : Submodule K V} {L : Submodule K W} (u : finrank K U ≤ 2) (t : finrank K L ≤ 2) :
    ∃ X, X.vec ∉ U ∧ (e X).vec ∉ L := by
  by_contra! h
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI : FiniteDimensional K W := Module.Finite.of_finite
  let j (w : L) : V := if n : w.val ≠ 0 then
    (e.symm (Point.ofVec K (P := fun _ => True) n trivial)).vec else 0
  let r : U ⊕ (L × K) → V := Sum.elim Subtype.val (fun a => a.2 • j a.1)
  have s : Function.Surjective r := by
    intro v
    by_cases b : v ∈ U
    · exact ⟨Sum.inl ⟨v,b⟩,rfl⟩
    have n : v ≠ 0 := fun m => b (m.symm ▸ U.zero_mem)
    let X : OrdinaryPoint K V := Point.ofVec K n trivial
    obtain ⟨c,k⟩ := X.coord (Point.ofVec_mem K n trivial)
    have a : X.vec ∉ U := fun m => b (k ▸ U.smul_mem c m)
    let w : L := ⟨_,h X a⟩
    refine ⟨Sum.inr (w,c),?_⟩
    change c • j w = v
    rw [show j w = X.vec from ?_,k]
    have g : w.val ≠ 0 := (e X).nz
    rw [show j w = _ from dif_pos g,Point.ofVec_eq (e X) g trivial (e X).mem,e.symm_apply_apply]
  have d := Nat.card_le_card_of_surjective r s
  rw [Nat.card_sum,Nat.card_prod,Module.natCard_eq_pow_finrank (K := K) (V := V),
    Module.natCard_eq_pow_finrank (K := K) (V := U),Module.natCard_eq_pow_finrank (K := K) (V := L)] at d
  exact (short_bound Finite.one_lt_card u t hi).not_ge d

variable {G : Type u} [Group G] {C : Cover (Special K V) G} {E : Cover (Special K W) G}
  (p : ℕ) [Fact p.Prime] [CharP K p]
include p hi

theorem outside_maps (m : Matches (ordinaryAction C) (ordinaryAction E) e)
    (X Y Z : OrdinaryPoint K V) (h : ¬ Joined X Y Z) : ¬ Joined (e X) (e Y) (e Z) := by
  intro b
  have d := plane_size K X.vec Y.vec
  obtain ⟨T,n,k⟩ := simultaneous_outside hi e d (plane_size K (e X).vec (e Y).vec)
  obtain ⟨g,a,t⟩ := linear_match p hi (d.trans (by decide)) (mt Joined.vector.mpr h) n
  have u : ordinaryAction C (C.π g) X = X :=
    C.hit _ g X.nz X.mem (by rw [a _ (plane_L K _ _)]; exact X.mem)
  have v : ordinaryAction C (C.π g) Y = Y :=
    C.hit _ g Y.nz Y.mem (by rw [a _ (plane_R K _ _)]; exact Y.mem)
  have w : ordinaryAction C (C.π g) Z = T := C.hit _ g Z.nz Z.mem (by rw [t]; exact T.mem)
  have y := Joined.action E (ordinary_admits K W) b (C.π g)
  change Joined (ordinaryAction E _ (e X)) (ordinaryAction E _ (e Y))
    (ordinaryAction E _ (e Z)) at y
  rw [←m,←m,←m,u,v,w] at y
  exact k (Joined.vector.mp y)

theorem ordinary_joins (hj : 35 < finrank K W) (m : Matches (ordinaryAction C) (ordinaryAction E) e)
    (X Y Z : OrdinaryPoint K V) : Joined X Y Z ↔ Joined (e X) (e Y) (e Z) := by
  refine ⟨fun a => Classical.byContradiction fun n => ?_,fun b => Classical.byContradiction fun n => outside_maps hi p m X Y Z n b⟩
  have t := outside_maps hj p m.symm _ _ _ n
  rw [e.symm_apply_apply,e.symm_apply_apply,e.symm_apply_apply] at t
  exact t a

end QIso.Supplement.Realization
