import Supplement.Recognition.Local
import Supplement.Normalizer.Implementers
import Supplement.Perpendicular

/-!
# Fixed vectors above an invariant subspace

A normalizer preserves the fixed space. A p-group also fixes a nonzero
vector on any nonzero invariant section, including a section of a
degenerate perpendicular space.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {T : Subgroup (V ≃ₗ[K] V)} {A N : Subgroup T}

def Preserves (A : Subgroup T) (U : Submodule K V) : Prop :=
  ∀ g ∈ A, ∀ x ∈ U, g.val x ∈ U

def fixed (N : Subgroup T) : Submodule K V where
  carrier := {x | ∀ g ∈ N, g.val x = x}
  zero_mem' g _ := map_zero g.val
  add_mem' {x y} a b g m := by rw [map_add,a g m,b g m]
  smul_mem' c x a g m := by rw [map_smul,a g m]

theorem fixed_stable (h : Normalizes A N) : Preserves A (fixed N) := by
  intro g m x hx k n
  have a := h _ (A.inv_mem m) _ n
  rw [inv_inv] at a
  have t := hx _ a
  change g.val.symm (k.val (g.val x)) = x at t
  exact g.val.symm_apply_eq.mp t

theorem fixes_proper (b : 2 < Nat.card N) : fixed N ≠ ⊤ := by
  intro e
  have h : Subsingleton N := by
    refine ⟨fun g h => Subtype.ext (Subtype.ext (LinearEquiv.ext fun x => ?_))⟩
    have m : x ∈ fixed N := by rw [e]; trivial
    exact (m _ g.property).trans (m _ h.property).symm
  have t : Nat.card N = 1 := Nat.card_eq_one_iff_unique.mpr ⟨h,inferInstance⟩
  omega

variable [Finite K] [Finite V] {p : ℕ} [Fact p.Prime] [CharP K p]

omit [Finite V] [Fact p.Prime] in
theorem field_power (p : ℕ) [CharP K p] : ∃ e > 0, Nat.card K = p ^ e := by
  letI := Fintype.ofFinite K
  obtain ⟨e,_,h⟩ := FiniteField.card K p
  refine ⟨e,?_,by rw [Nat.card_eq_fintype_card]; exact h⟩
  by_contra! t
  have k : 1 < Fintype.card K := Fintype.one_lt_card
  have z : (e : ℕ) = 0 := by omega
  rw [z,pow_zero] at h
  omega

omit [Fact p.Prime] in
theorem divides (p : ℕ) [CharP K p] [Nontrivial V] : p ∣ Nat.card V := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  obtain ⟨e,pos,eq⟩ := field_power (K := K) p
  rw [Module.natCard_eq_pow_finrank (K := K) (V := V),eq,←pow_mul]
  exact dvd_pow_self _ (Nat.mul_pos pos (finrank_pos (R := K) (M := V))).ne'

theorem fixed_mod (pg : IsPGroup p N) {L U : Submodule K V}
    (l : Preserves N L) (u : Preserves N U) (nz : ¬ U ≤ L) :
    ∃ x ∈ U, x ∉ L ∧ ∀ g ∈ N, g.val x - x ∈ L := by
  letI : Finite (V ⧸ L) := Finite.of_surjective _ (Submodule.Quotient.mk_surjective L)
  let W := U.map L.mkQ
  let a (g : N) := L.mapQ L g.val.val.toLinearMap (fun _ m => l _ g.property _ m)
  have ok (g : N) (x : W) : a g x.val ∈ W := by
    obtain ⟨y,hy,eq⟩ := mem_map.mp x.property
    rw [←eq]
    exact mem_map.mpr ⟨_,u _ g.property _ hy,rfl⟩
  letI : MulAction N W := {
    smul g x := ⟨a g x.val,ok g x⟩
    one_smul x := by
      apply Subtype.ext
      change a 1 x.val = x.val
      obtain ⟨y,t⟩ := Submodule.Quotient.mk_surjective L x.val
      rw [←t]
      rfl
    mul_smul g h x := by
      apply Subtype.ext
      change a (g*h) x.val = a g (a h x.val)
      obtain ⟨y,t⟩ := Submodule.Quotient.mk_surjective L x.val
      rw [←t]
      rfl }
  have nt : Nontrivial W := by
    obtain ⟨x,hx,m⟩ := Set.not_subset.mp (show ¬(U : Set V) ⊆ L from nz)
    exact ⟨⟨_,mem_map.mpr ⟨x,hx,rfl⟩⟩,0,fun e =>
      m ((Submodule.Quotient.mk_eq_zero L).mp (congrArg Subtype.val e))⟩
  have z : (0 : W) ∈ MulAction.fixedPoints N W :=
    fun g => Subtype.ext (map_zero (a g))
  obtain ⟨x,f,n⟩ := pg.exists_fixed_point_of_prime_dvd_card_of_fixed_point W
    (divides (K := K) p) z
  obtain ⟨y,hy,t⟩ := mem_map.mp x.property
  refine ⟨y,hy,fun m => n (Subtype.ext (t.symm.trans ((Submodule.Quotient.mk_eq_zero L).mpr m)).symm),
    fun g m => ?_⟩
  have e : a ⟨g,m⟩ x.val = x.val := congrArg Subtype.val (f ⟨g,m⟩)
  rw [←t] at e
  exact (Submodule.Quotient.eq L).mp e

theorem fixed_nonzero [Nontrivial V] (pg : IsPGroup p N) : fixed N ≠ ⊥ := by
  obtain ⟨x,_,n,m⟩ := fixed_mod pg (L := ⊥) (U := ⊤)
    (fun g _ y hy => by rw [mem_bot] at hy; rw [hy,map_zero]; exact zero_mem _)
    (fun _ _ _ _ => trivial) (by
      obtain ⟨y,k⟩ := exists_ne (0 : V)
      exact fun h => k ((mem_bot K).mp (h (show y ∈ (⊤ : Submodule K V) from trivial))))
  have h : x ∈ fixed N := fun g t => sub_eq_zero.mp ((mem_bot K).mp (m g t))
  exact fun e => n (e ▸ h)

end QIso.Supplement.Recognition
