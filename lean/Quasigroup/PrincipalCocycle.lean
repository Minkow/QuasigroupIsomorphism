import Quasigroup.AverageCosets
import Quasigroup.TrivialKernel

/-! Normalize a cocycle, pass through a tame subgroup and handle
commuting independent factors. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing.Patch
open Moving Module
universe u v w i
variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    {V : Type v} [AddCommGroup V] [DistribMulAction G V] (P : Patch G V)

def changeOrigin (z : V) : Patch G V :=
  fromFunction (fun g => P.error g - (g • z-z)) (by
    intro x y
    dsimp only
    rw [P.cocycle,mul_smul,smul_sub,smul_sub]
    abel)

theorem changed (z : V) (g : G) :
    (P.changeOrigin z).error g = P.error g-(g • z-z) := fromFunction_value _ _ _

theorem changed_zero (z : V) (g : G) :
    g ∈ (P.changeOrigin z).homogeneous ↔ P.error g = g • z-z := by
  change (P.changeOrigin z).error g = 0 ↔ _
  rw [changed,sub_eq_zero]

theorem combine_origins {z : V} (h : (P.changeOrigin z).Principal) : P.Principal := by
  obtain ⟨w,e⟩ := h
  refine ⟨w+z,fun g => ?_⟩
  have t := e g
  rw [P.changed,sub_eq_iff_eq_add] at t
  rw [t,smul_add]
  abel

theorem all_zero (h : P.homogeneous = ⊤) : P.Principal :=
  ⟨0,fun g => by
    rw [smul_zero,sub_zero]
    exact (show g ∈ P.homogeneous by rw [h]; exact Subgroup.mem_top _)⟩

variable {H L : Subgroup G} {z : V}

theorem killed (h : P.PrincipalOn H z) : H ≤ (P.changeOrigin z).homogeneous :=
  fun g hg => (P.changed_zero _ _).mpr (h g hg)

theorem principal_on : (P.on H).Principal ↔ ∃ z, P.PrincipalOn H z := by
  constructor
  · rintro ⟨w,e⟩
    refine ⟨w,fun g hg => ?_⟩
    exact (P.on_value ⟨g,hg⟩).symm.trans (e ⟨g,hg⟩)
  rintro ⟨w,e⟩
  exact ⟨w,fun g => (P.on_value g).trans (e _ g.property)⟩

theorem commute_fixed {g x : G} (h : x ∈ P.homogeneous) (eq : Commute x g) :
    x • P.error g = P.error g := by
  have e := congrArg P.error eq.eq
  rw [P.cocycle,P.cocycle,show P.error x = 0 from h,zero_add,smul_zero,add_zero] at e
  exact e

theorem independent (on₁ : (P.on H).Principal) (gen : H ⊔ L = ⊤)
    (comm : ∀ x ∈ H, ∀ g ∈ L, Commute x g)
    (fix : ∀ v : V, (∀ x ∈ H, x • v = v) → v = 0) :
    P.Principal := by
  obtain ⟨w,e⟩ := P.principal_on.mp on₁
  have h := P.killed e
  apply P.combine_origins (z := w)
  apply all_zero
  apply top_unique
  rw [← gen]
  refine sup_le h ?_
  intro g hg
  exact fix _ (fun x hx => (P.changeOrigin w).commute_fixed (h hx) (comm _ hx _ hg))

variable [vec : Module (ZMod p) V]
include vec

theorem tame [Finite G] (hp : ¬ p ∣ Nat.card G) : P.Principal := by
  apply average_cosets (p := p) (P := P) (H := ⊥) (z := 0)
  · intro g hg
    rw [Subgroup.mem_bot.mp hg,P.identity,smul_zero,sub_zero]
  rwa [Subgroup.index_bot]

theorem reduce_tame [Finite H] (hp : ¬ p ∣ Nat.card H)
    (suffices_zero : ∀ R : Patch G V, H ≤ R.homogeneous → R.Principal) :
    P.Principal := by
  obtain ⟨w,e⟩ := P.principal_on.mp ((P.on H).tame hp)
  exact P.combine_origins (suffices_zero _ (P.killed e))

end QIso.Gluing.Patch
