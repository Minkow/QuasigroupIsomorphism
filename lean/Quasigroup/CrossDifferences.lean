import Quasigroup.CrossSpan

/-! Products with distinct indices. Restriction of a product to a
stable additive subgroup preserves the vanishing bound. -/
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

def word (ρ : Rep G M) (s : I → G) (L : List I) : End M :=
  (L.map (fun i => act ρ (s i) - 1)).prod

theorem word_nil : word ρ s [] = 1 := rfl

theorem word_cons (i : I) (L : List I) :
    word ρ s (i::L) = (act ρ (s i)-1) * word ρ s L := rfl

theorem word_append (L T : List I) :
    word ρ s (L++T) = word ρ s L * word ρ s T := by
  simp only [word,List.map_append,List.prod_append]

theorem word_comm (L : List I) (c : ∀ i ∈ L, Commute x (s i)) :
    Commute (act ρ x) (word ρ s L) := by
  apply Commute.list_prod_right
  intro a h
  obtain ⟨i,m,rfl⟩ := List.mem_map.mp h
  exact ((c i m).map _).sub_right (Commute.one_right _)

def Kills (ρ : Rep G M) (s : I → G) (n : ℕ) : Prop :=
  ∀ L : List I, L.Nodup → n ≤ L.length → word ρ s L = 0

def Triple (ρ : Rep G M) (s : I → G) : Prop :=
  ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    (act ρ (s i)-1)*(act ρ (s j)-1)*(act ρ (s k)-1) = 0

theorem Triple.kills (h : Triple ρ s) : Kills ρ s 3 := by
  rintro (_|⟨i,_|⟨j,_|⟨k,L⟩⟩⟩) d t <;> try simp at t
  simp only [List.nodup_cons,List.mem_cons,not_or] at d
  rw [word_cons,word_cons,word_cons,←mul_assoc,←mul_assoc,
    h i j k d.1.1 d.2.1.1 d.1.2.1,zero_mul]

theorem Kills.weaken {m : ℕ} (h : Kills ρ s n) (le : n ≤ m) : Kills ρ s m :=
  fun L d t => h L d (le.trans t)

theorem word_part (h : Stable ρ U) (L : List I) (v : U) :
    (word (part h) s L v).val = word ρ s L v.val := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    change act ρ (s i) (word (part h) s L v).val - (word (part h) s L v).val =
      act ρ (s i) (word ρ s L v.val) - word ρ s L v.val
    rw [ih]

theorem Kills.restrict (q : Kills ρ s n) (h : Stable ρ U) : Kills (part h) s n := by
  intro L d t
  apply AddMonoidHom.ext
  intro v
  apply Subtype.ext
  rw [word_part,q L d t]
  rfl

end QIso.Cross
