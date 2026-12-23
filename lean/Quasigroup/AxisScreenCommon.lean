import Quasigroup.AxisOrbitSuccess
import Quasigroup.SmallScreen

/-! Specify one distribution of conjugators for every subgroup of bounded index. At each successful draw the three letters lie in that subgroup and pass its small-coefficient screen. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisScreen
open Subgroup AxisRank AxisOrbit Cross
universe u v w
variable {G W B : Type u} [Group G] [Group W] [Group B]
    {p l q d a r h b : ℕ} {s : Fin 3 → G}
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 15400
set_option synthInstance.maxHeartbeats 190000

def turn (s : Fin 3 → G) (g : G) := fun i => g * s i * g⁻¹

def Pass (s : Fin 3 → G) (H : Subgroup G) (p a : ℕ) : Prop :=
  ∃ t : Fin 3 → H, (∀ i, (t i).val = s i) ∧ Screen.{u,u} t p a

def draws (Y : Type v) (P : Y → Prop) (b : ℕ) :=
  Nat.card Y ≤ 2^b * Nat.card {y // P y}

def Covered (s : Fin 3 → G) (p d a h : ℕ) : Prop :=
  ∃ (Y : Type u) (_ : Finite Y) (_ : Nonempty Y) (f : Y → G),
    ∀ H : Subgroup G, H.index ≤ 2^d →
      draws Y (fun y => Pass (turn s (f y)) H p a) h

theorem draws.mono {Y : Type v} [Finite Y] {P Q : Y → Prop}
    (g : draws Y P b) (e : ∀ y, P y → Q y) : draws Y Q b :=
  le_trans g (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective
    (Set.inclusion (show {y | P y} ⊆ {y | Q y} from fun _ m => e _ m))
    (Set.inclusion_injective _)))

theorem turn_common (t : Common s q) (g : G) : Common (turn s g) q :=
  ⟨fun i j => (t.comm i j).map (MulAut.conj g),
    fun i => by change (MulAut.conj g (s i))^q = 1; rw [←map_pow,t.exp,map_one]⟩

theorem pass_map (f : G →* W) {H : Subgroup W}
    (h : Pass s (H.comap f) p a) : Pass (f ∘ s) H p a := by
  obtain ⟨t,pos,test⟩ := h
  let k : H.comap f →* H := (f.comp (H.comap f).subtype).codRestrict H (fun g => g.property)
  refine ⟨k ∘ t,fun i => congrArg f (pos i),?_⟩
  intro M _ _ e size le ρ
  exact test size le (ρ.comp k)

end QIso.AxisScreen

