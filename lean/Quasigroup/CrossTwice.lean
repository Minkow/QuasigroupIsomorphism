import Quasigroup.CrossReplace

/-! Two successive replacements reduce all positions to one
periodic element. Its difference cannot be nonzero and nilpotent. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cross
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {A B H R : Subgroup G}

local notation "End" => AddMonoid.End
variable {M : Type v} [AddCommGroup M] {x y : G} {U : AddSubgroup M}

variable {p l a b : ℕ}

variable {I : Type w} {s : I → G} {ρ : Rep G M} {n : ℕ}

theorem Apart.of_commutes {g : I → G}
    (self : ∀ i j, i ≠ j → Commute (s i) (s j))
    (tail : ∀ i j, i ≠ j → Commute (g i) (s j))
    (own : ∀ i j, i ≠ j → Commute (g i) (g j)) :
    Apart s g := by
  refine ⟨self,tail,?_⟩
  intro i j e
  have a := tail i j e
  have b := own i j e
  rw [commutatorElement_def]
  exact ((a.mul_right b).mul_right a.inv_right).mul_right b.inv_right

theorem word_constant (ρ : Rep G M) (t : G) (L : List I) :
    word ρ (fun _ => t) L = (act ρ t-1)^L.length := by
  induction L with
  | nil => rw [word_nil,List.length_nil,pow_zero]
  | cons _ _ ih => rw [word_cons,ih,List.length_cons,pow_succ']

def Twice (s : I → G) (t : G) : Prop :=
  ∃ g h : I → G, Apart s g ∧ Apart (fun i => ⁅s i,g i⁆) h ∧
    ∀ i, ⁅⁅s i,g i⁆,h i⁆ = t

theorem Twice.fix {t : G} (h : Twice s t) (cop : Nat.Coprime p l)
    (tor : ∀ v : M, l • v = 0) (per : t^p = 1) {L : List I}
    (d : L.Nodup) (len : L.length = n+1) (z : word ρ s L = 0) :
    t ∈ ρ.ker := by
  obtain ⟨a,b,A,B,e⟩ := h
  have r := B.replace d (A.replace d z)
  rw [show (fun i => ⁅⁅s i,a i⁆,b i⁆) = fun _ => t from funext e,word_constant,len] at r
  apply (act_iff ρ _).mp
  by_contra ne
  exact persists cop (end_tor tor) (by rw [←map_pow,per,map_one]) ne n r

theorem Twice.nine {s : Fin 9 → G} {t : G} (h : Twice s t) (cop : Nat.Coprime p l)
    (tor : ∀ v : M, l • v = 0) (per : t^p = 1) (z : Kills ρ s 9) :
    t ∈ ρ.ker :=
  h.fix cop tor per (List.nodup_finRange 9) (n := 8) List.length_finRange
    (z _ (List.nodup_finRange 9) List.length_finRange.ge)

end QIso.Cross
