import Supplement.Recognition.Local

/-!
# Comparing two coset actions of the same group
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Subgroup
universe u v w
variable {G : Type u} {X : Type v} {Y : Type w} [Group G] (ρ : G →* Equiv.Perm X) (σ : G →* Equiv.Perm Y)

def Transitive : Prop := ∀ x y : X, ∃ g, ρ g x = y

def stab (x : X) : Subgroup G where
  carrier := {g | ρ g x = x}
  one_mem' := by change ρ 1 x = x; rw [map_one]; rfl
  mul_mem' {g h} a b := by
    change ρ (g*h) x = x
    rw [map_mul,Equiv.Perm.mul_apply,show ρ h x = x from b]
    exact a
  inv_mem' {g} a := by
    change ρ g⁻¹ x = x
    rw [map_inv]
    exact (ρ g).symm_apply_eq.mpr (Eq.symm a)

theorem stab_iff (x : X) (a b : G) : a⁻¹*b ∈ stab ρ x ↔ ρ a x = ρ b x := by
  change ρ _ x = x ↔ _
  rw [map_mul,map_inv,Equiv.Perm.mul_apply]
  exact (ρ a).symm_apply_eq.trans eq_comm

theorem coset_iff (x : X) (a b : G) :
    (a : G ⧸ stab ρ x) = (b : G ⧸ stab ρ x) ↔ ρ a x = ρ b x :=
  QuotientGroup.eq.trans (stab_iff ρ x a b)

variable {ρ σ}

theorem Transitive.index (t : Transitive ρ) (x : X) : (stab ρ x).index = Nat.card X := by
  choose f h using t x
  let j (y : X) := (f y : G ⧸ stab ρ x)
  have i : Function.Injective j := by
    intro y z k
    have e := (coset_iff ρ x _ _).mp k
    rwa [h,h] at e
  have s : Function.Surjective j := by
    intro u
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective u
    exact ⟨ρ a x,(coset_iff ρ x _ _).mpr (h _)⟩
  exact (index_eq_card _).trans (Nat.card_congr (Equiv.ofBijective j ⟨i,s⟩)).symm

def Matches (ρ : G →* Equiv.Perm X) (σ : G →* Equiv.Perm Y) (e : X ≃ Y) :=
  ∀ g x, e (ρ g x) = σ g (e x)

theorem match_of_stab (a : Transitive ρ) (b : Transitive σ) (x : X) (y : Y)
    (eq : stab ρ x = stab σ y) : ∃ e : X ≃ Y, Matches ρ σ e := by
  choose f h using a x
  have both (g k : G) : ρ g x = ρ k x ↔ σ g y = σ k y := by
    rw [←stab_iff,←stab_iff,eq]
  let j (z : X) := σ (f z) y
  have t (g : G) : j (ρ g x) = σ g y := (both _ _).mp (h _)
  have i : Function.Injective j := by
    intro u v e
    have k := (both (f u) (f v)).mpr e
    rwa [h,h] at k
  have s : Function.Surjective j := by
    intro z
    obtain ⟨g,rfl⟩ := b y z
    exact ⟨_,t g⟩
  refine ⟨Equiv.ofBijective j ⟨i,s⟩,fun g z => ?_⟩
  obtain ⟨k,rfl⟩ := a x z
  change j (ρ g (ρ k x)) = σ g (j (ρ k x))
  rw [t,←Equiv.Perm.mul_apply,←map_mul,t,map_mul,Equiv.Perm.mul_apply]

structure Least (p : ℕ) (ρ : G →* Equiv.Perm X) : Prop where
  moves : Transitive ρ
  witness : ∀ x, Local p (stab ρ x)
  bound : ∀ A : Subgroup G, Local p A → Nat.card X ≤ A.index

def Sharp (p : ℕ) (ρ : G →* Equiv.Perm X) : Prop :=
  ∀ A : Subgroup G, Local p A → A.index = Nat.card X → ∃ x, A = stab ρ x

variable {p : ℕ} [Nonempty X] [Nonempty Y]

omit [Nonempty X] in
theorem Least.order (a : Least p ρ) (b : Least p σ) : Nat.card X ≤ Nat.card Y := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  exact (b.moves.index y) ▸ a.bound _ (b.witness y)

theorem Least.compare (a : Least p ρ) (b : Least p σ) (unique : Sharp p σ) :
    ∃ e : X ≃ Y, Matches ρ σ e := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have eq := (a.moves.index x).trans (Nat.le_antisymm (a.order b) (b.order a))
  obtain ⟨y,h⟩ := unique _ (a.witness x) eq
  exact match_of_stab a.moves b.moves x y h

end QIso.Supplement.Recognition
