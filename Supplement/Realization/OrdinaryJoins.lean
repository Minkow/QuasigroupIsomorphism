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

theorem unique_multiple {X Y : OrdinaryPoint K V} {a b : Kˣ}
    (h : a.val • X.vec = b.val • Y.vec) : X = Y ∧ a = b := by
  have l := X.same Y (smul_ne_zero a.ne_zero X.nz) (X.line.smul_mem a.val X.mem)
    (h.symm ▸ Y.line.smul_mem b.val Y.mem)
  subst Y
  exact ⟨rfl,Units.ext (smul_left_injective K X.nz h)⟩

variable [Finite K] [Finite V] [Finite W] (hi : 2 < finrank K V)
  {e : OrdinaryPoint K V ≃ OrdinaryPoint K W}

theorem short_bound {q a b n : ℕ} (h : 1 < q) (u : a ≤ 2) (t : b ≤ 2) (k : 2 < n) :
    (q^a - 1) + (q^b - 1) < q^n - 1 := by
  have r := Nat.pow_le_pow_right (Nat.zero_lt_of_lt h) u
  have s := Nat.pow_le_pow_right (Nat.zero_lt_of_lt h) t
  have v : q^2 + q^2 ≤ q^n := by
    rw [←two_mul]
    calc
      _ ≤ q * q^2 := Nat.mul_le_mul_right _ h
      _ = q^3 := (pow_succ' q 2).symm
      _ ≤ q^n := Nat.pow_le_pow_right (by omega) k
  have j : 0 < q^2 := pow_pos (by omega) _
  omega

include hi in
theorem simultaneous_outside (e : OrdinaryPoint K V ≃ OrdinaryPoint K W)
    {U : Submodule K V} {L : Submodule K W} (u : finrank K U ≤ 2) (t : finrank K L ≤ 2) :
    ∃ X, X.vec ∉ U ∧ (e X).vec ∉ L := by
  by_contra! h
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI : FiniteDimensional K U := Module.Finite.of_finite
  letI : FiniteDimensional K L := Module.Finite.of_finite
  let r (w : OrdinaryPoint K V × Kˣ) : {x : U // x ≠ 0} ⊕ {x : L // x ≠ 0} :=
    if b : w.1.vec ∈ U then
      Sum.inl ⟨⟨_,U.smul_mem w.2.val b⟩,fun k =>
        smul_ne_zero w.2.ne_zero w.1.nz (congrArg Subtype.val k)⟩
    else
      Sum.inr ⟨⟨_,L.smul_mem w.2.val (h _ b)⟩,fun k =>
        smul_ne_zero w.2.ne_zero (e w.1).nz (congrArg Subtype.val k)⟩
  have s : Function.Injective r := by
    rintro ⟨X,a⟩ ⟨Y,b⟩ f
    dsimp only [r] at f
    split at f <;> split at f
    · have z : a.val • X.vec = b.val • Y.vec :=
        congrArg (fun v : {x : U // x ≠ 0} => v.val.val) (Sum.inl.inj f)
      exact Prod.ext (unique_multiple z).1 (unique_multiple z).2
    · contradiction
    · contradiction
    · have z : a.val • (e X).vec = b.val • (e Y).vec :=
        congrArg (fun v : {x : L // x ≠ 0} => v.val.val) (Sum.inr.inj f)
      exact Prod.ext (e.injective (unique_multiple z).1) (unique_multiple z).2
  have d := Nat.card_le_card_of_injective _ s
  rw [Nat.card_prod,Nat.card_units,Nat.card_sum,punctured,punctured,
    Module.natCard_eq_pow_finrank (K := K) (V := U),Module.natCard_eq_pow_finrank (K := K) (V := L)] at d
  have w := ordinary_formula K V
  dsimp only at w
  have b := short_bound (Finite.one_lt_card (α := K)) u t hi
  omega

variable {G : Type u} [Group G] {C : Cover (Special K V) G} {E : Cover (Special K W) G}
  (p : ℕ) [Fact p.Prime] [CharP K p]
include p hi

theorem outside_maps (m : Matches (ordinaryAction C) (ordinaryAction E) e)
    (X Y Z : OrdinaryPoint K V) (h : ¬ Joined X Y Z) : ¬ Joined (e X) (e Y) (e Z) := by
  intro b
  have d := plane_size K X.vec Y.vec
  obtain ⟨T,n,k⟩ := simultaneous_outside hi e d (plane_size K (e X).vec (e Y).vec)
  obtain ⟨g,a,c,_,t⟩ := linear_match p (Or.inl hi) (mt Joined.vector.mpr h) n
  have u : ordinaryAction C (C.π g) X = X :=
    C.hit _ g X.nz X.mem (by rw [a _ (plane_L K _ _)]; exact X.mem)
  have v : ordinaryAction C (C.π g) Y = Y :=
    C.hit _ g Y.nz Y.mem (by rw [a _ (plane_R K _ _)]; exact Y.mem)
  have w : ordinaryAction C (C.π g) Z = T := C.hit _ g Z.nz Z.mem (by rw [t]; exact T.line.smul_mem c T.mem)
  have y := Joined.action E (ordinary_admits K W) b (C.π g)
  change Joined (ordinaryAction E _ (e X)) (ordinaryAction E _ (e Y))
    (ordinaryAction E _ (e Z)) at y
  rw [←m,←m,←m,u,v,w] at y
  exact k (Joined.vector.mp y)

theorem ordinary_joins (hj : 2 < finrank K W) (m : Matches (ordinaryAction C) (ordinaryAction E) e)
    (X Y Z : OrdinaryPoint K V) : Joined X Y Z ↔ Joined (e X) (e Y) (e Z) := by
  refine ⟨fun a => Classical.byContradiction fun n => ?_,fun b => Classical.byContradiction fun n => outside_maps hi p m X Y Z n b⟩
  have t := outside_maps hj p m.symm _ _ _ n
  rw [e.symm_apply_apply,e.symm_apply_apply,e.symm_apply_apply] at t
  exact t a

end QIso.Supplement.Realization
