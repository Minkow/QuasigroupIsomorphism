import Quasigroup.SharedFew

/-! Bits of information about a move. A code is required to separate only pairs of moves compatible with the current target. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shared
open Finset
universe u v w i j s t a b c
variable {Ω : Type u} {J : Type v} {A : Type w} {B : Type i} {I : Type j}
  {R : Ω → Prop} {D : J → Ω → Prop} {n m k r : ℕ} {f : Ω → A} {g : Ω → B}
variable {P Q : Ω → Ω → Prop}

def Code (R : Ω → Prop) (k : ℕ) (P : Ω → Ω → Prop) :=
  ∃ c : Ω → Fin (2^k), ∀ e t, R e → R t → c e = c t → P e t

theorem encode (h : Few R (2^k) f) (a : ∀ e t, R e → R t → f e = f t → P e t) :
    Code R k P := by
  obtain ⟨S,b,v⟩ := h
  let w : S ↪ Fin (2^k) := (Fintype.equivFin S).toEmbedding.trans
    (Fin.castLEEmb (by simpa using b))
  let y := fun e => if u : R e then w ⟨f e,v e u⟩ else ⟨0,by positivity⟩
  refine ⟨y,fun e t u z l => a e t u z ?_⟩
  dsimp only [y] at l
  rw [dif_pos u,dif_pos z] at l
  exact congrArg Subtype.val (w.injective l)

theorem fin (c : Ω → Fin n) : Few R n c := ⟨univ,by simp,fun _ _ => mem_univ _⟩

theorem Code.read (h : Code R k P) (a : ∀ e t, R e → R t → P e t → f e = f t) :
    Few R (2^k) f := by
  obtain ⟨c,v⟩ := h
  exact (fin c).refine (fun e t u z l => a e t u z (v e t u z l))

theorem Code.weaken (h : Code R k P) (b : k ≤ r) :
    Code R r P := by
  obtain ⟨c,a⟩ := h
  exact encode ((fin c).weaken (Nat.pow_le_pow_right (by decide) b)) a

theorem Code.imp (h : Code R k P) (a : ∀ e t, R e → R t → P e t → Q e t) :
    Code R k Q := by
  obtain ⟨c,v⟩ := h
  exact ⟨c,fun e t u z l => a e t u z (v e t u z l)⟩

theorem Code.both (h : Code R k P) (y : Code R r Q) :
    Code R (k+r) (fun e t => P e t ∧ Q e t) := by
  obtain ⟨c,v⟩ := h
  obtain ⟨a,b⟩ := y
  have l := (fin (R := R) c).prod (fin a)
  rw [← pow_add] at l
  exact encode l fun e t u z m =>
    ⟨v e t u z (congrArg Prod.fst m),b e t u z (congrArg Prod.snd m)⟩

theorem Code.all [Fintype I] {S : I → Ω → Ω → Prop}
    (h : ∀ i, Code R k (S i)) :
    Code R (k*Fintype.card I) (fun e t => ∀ i, S i e t) := by
  unfold Code at h
  choose c v using h
  have l := Few.pi (R := R) (F := c) fun i => fin (c i)
  rw [← pow_mul] at l
  exact encode l (fun e t u z m i => v i e t u z (congrFun m i))

end QIso.Shared

