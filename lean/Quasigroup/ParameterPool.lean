import Quasigroup.ZCoordinates

/-! A finite set of raw parameter images. Only the starting point,
contraction, frame and the origin are guessed. Every record consists
of bounded lists of marked names. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Parameters
open Finset Prefix Rank FSize
universe u v
variable {X : Type u} [DecidableEq X] {Y : Type v} [DecidableEq Y]
    {R : Rank Y} {h r n s : ℕ}

abbrev Raw (X : Type u) := List X × List X × X
abbrev Ticket (X : Type u) := X × List X × List (Raw X) × List (Raw X)

def pieces (T : Finset X) (h r : ℕ) : Finset (Raw X) :=
  lists T r ×ˢ lists T (slots h r) ×ˢ T

def pool (T : Finset X) (h C : ℕ) : Finset (Ticket X) :=
  T ×ˢ lists T (b h C) ×ˢ lists (pieces T (bridge h) 64) 4 ×ˢ lists (pieces T (bridge h) 64) 5

def length (h C : ℕ) := 1 + b h C + (64 + slots (bridge h) 64 + 2)*9

theorem piece_bound (T : Finset X) (h r : ℕ) :
    (pieces T h r).card ≤ (T.card+1)^(r + slots h r + 1) := by
  rw [pieces,card_product,card_product,pow_succ,pow_add,mul_assoc]
  exact Nat.mul_le_mul (lists_bound _ _) (Nat.mul_le_mul (lists_bound _ _) (Nat.le_succ _))

theorem bound (T : Finset X) (h C : ℕ) :
    (pool T h C).card ≤ (T.card+1)^length h C := by
  let P := pieces T (bridge h) 64
  have e : P.card+1 ≤ (T.card+1)^(64+slots (bridge h) 64+2) := by
    rw [pow_succ,mul_add,mul_one]
    by_cases b : T.card = 0
    · have z : P.card = 0 := by simp [P,pieces,b]
      simp [b,z]
    have g := (piece_bound T (bridge h) 64).trans (Nat.le_mul_of_pos_right _ (by omega : 0 < T.card))
    exact Nat.add_le_add g (Nat.one_le_pow _ _ (by omega))
  rw [pool,card_product,card_product,card_product,length,pow_add,pow_add,pow_one,
    pow_mul,show 9 = 4+5 by rfl,pow_add,mul_assoc]
  exact Nat.mul_le_mul (Nat.le_succ _)
    (Nat.mul_le_mul (lists_bound _ _) (Nat.mul_le_mul
      ((lists_bound P 4).trans (Nat.pow_le_pow_left e _))
      ((lists_bound P 5).trans (Nat.pow_le_pow_left e _))))

theorem entry {L : List X} {T : Finset X} (le : L.length ≤ s) (ok : ∀ x ∈ L, x ∈ T) :
    L ∈ lists T s := by
  induction s generalizing L with
  | zero =>
    cases L with
    | nil => simp [lists]
    | cons => simp at le
  | succ n ih =>
    rw [lists]
    cases L with
    | nil => exact mem_insert_self _ _
    | cons a L =>
      exact mem_insert_of_mem (mem_image.mpr ⟨(a,L),mem_product.mpr
        ⟨ok a List.mem_cons_self,ih (Nat.le_of_succ_le_succ le)
          (fun x hx => ok x (List.mem_cons_of_mem _ hx))⟩,rfl⟩)

def raw (i : Y ↪ X) (c : R.Code h r) : Raw X :=
  (c.P.toList.map i,c.U.map i,i c.pt)

omit [DecidableEq X] in
theorem series (i : Y ↪ X) : Function.Injective (fun S : Finset Y => S.toList.map i) := by
  intro S T h
  simpa using congrArg List.toFinset ((List.map_injective_iff.mpr i.injective) h)

omit [DecidableEq X] in
theorem unique (i : Y ↪ X) : Function.Injective (raw (R := R) (h := h) (r := r) i) := by
  rintro ⟨P,U,x,_⟩ ⟨S,V,y,_⟩ e
  simp only [raw,Prod.mk.injEq,Code.mk.injEq] at e ⊢
  exact ⟨series i e.1,(List.map_injective_iff.mpr i.injective) e.2.1,i.injective e.2.2⟩

theorem piece [Fintype X] (i : Y ↪ X) (c : R.Code h r) : raw i c ∈ pieces univ h r := by
  refine mem_product.mpr ⟨entry ?_ (fun _ _ => mem_univ _),
    mem_product.mpr ⟨entry ?_ (fun _ _ => mem_univ _),mem_univ _⟩⟩
  · simpa [raw] using c.size
  simpa [raw] using c.length

end QIso.Geometry.Parameters
