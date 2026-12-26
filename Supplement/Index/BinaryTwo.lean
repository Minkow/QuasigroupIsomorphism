import Supplement.Index.BinaryOne

/-!
# Independent binary rows

With two pivots in different columns, keep the second row trivial
at the first pivot. We can prescribe all unreserved entries in both
rows independently. Five columns suffice for the required bound.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index
open Subgroup MulAction
universe u v w
variable {G : Type u} [Group G] {Z : Type v} [CommGroup Z] {X : Type w} [MulAction G X]
universe i j
variable {I : Type i} {W : Type j}
namespace Binary
variable {A B : W → I → Z} {i j : I} [Finite I] [Finite W]


def insertAt (i : I) (z : Z) (t : ExceptAt i → Z) (k : I) : Z :=
  if n : k = i then z else t ⟨k,n⟩

omit [Finite I] [CommGroup Z] in
theorem insert_injective (i : I) (z : Z) : Function.Injective (insertAt i z) := by
  intro a b e
  funext j
  have t := congrFun e j.val
  simpa [insertAt,j.property] using t

theorem independent (h : Acts A B) (d : Nat.card Z = 2) (r : 5 ≤ Nat.card I)
    (w : W) (m : A w i ≠ 1) (n : B w j ≠ 1) (p : A w j = 1) :
    3 * (2 ^ Nat.card I - 1) ≤ Nat.card W := by
  letI := Nat.finite_of_card_ne_zero (d.trans_ne (by decide))
  have ne : j ≠ i := fun e => m (e ▸ p)
  let k : ExceptAt i := ⟨j,ne⟩
  let U := ExceptAt i → Z
  let T := ExceptAt k → Z
  let t (x : T) := insertAt i 1 (insertAt k (B w j) x)
  have jnz (x : T) : t x j ≠ 1 := by
    show insertAt i 1 _ j ≠ 1
    simpa [insertAt,ne,k] using n
  choose a b c using fun x : T => h.symm.set d w n (t x) (jnz x)
  have e (x : T) : A (a x) = A w := c x p
  have nz (x : T) : A (a x) i ≠ 1 := by rw [e]; exact m
  have z (x : T) : B (a x) i = 1 := by rw [b]; simp [t,insertAt]
  choose f g l using fun (x : T) (u : U) => h.set d (a x) (nz x) (insertAt i (A w i) u)
    (by simpa [insertAt] using m)
  let F : T × U → W := fun y => f y.1 y.2
  have inj : Function.Injective F := by
    rintro ⟨x,u⟩ ⟨y,v⟩ eq
    change f x u = f y v at eq
    apply Prod.ext
    · apply insert_injective k (B w j)
      apply insert_injective i 1
      change t x = t y
      rw [←b x,←b y,←l x u (z x),←l y v (z y),eq]
    · apply insert_injective i (A w i)
      exact (g x u).symm.trans ((congrArg A eq).trans (g y v))
  have card := Nat.card_le_card_of_injective _ inj
  unfold T U at card
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fun,except_card,except_card,d] at card
  have b₁ : 8 ≤ 2^(Nat.card I-1-1) := Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 3 ≤ Nat.card I-1-1)
  have l₁ := (Nat.mul_le_mul_right _ b₁).trans card
  have a₁ : 2^(Nat.card I-1)*2 = 2^Nat.card I := Nat.pow_sub_mul_pow 2 (by omega : 1 ≤ Nat.card I)
  omega

theorem bound (h : Acts A B) (d : Nat.card Z = 2) (r : 5 ≤ Nat.card I)
    (left : Adds A B) (right : Adds B A) (w : W) (m : A w i ≠ 1) :
    3 * (2 ^ Nat.card I - 1) ≤ Nat.card W := by
  let t : I → Z := fun j => if j = i then A w i else 1
  obtain ⟨v,a,_⟩ := h.set d w m t (by simpa [t] using m)
  have k : A v i ≠ 1 := by simpa [a,t] using m
  by_cases e : ∃ j, j ≠ i ∧ B v j ≠ 1
  · obtain ⟨j,n,z⟩ := e
    exact independent h d r v k z (by simp [a,t,n])
  push_neg at e
  by_cases f : B v i = 1
  · exact three h d left right v k (funext fun j => by
      by_cases u : j = i
      · exact u.symm ▸ f
      exact e j u)
  obtain ⟨u,b,c⟩ := left v
  apply three h d left right u (i := i) (by rw [b]; exact k)
  rw [c]
  funext j
  change B v j * A v j = 1
  by_cases l : j = i
  · rw [l,equal d f k,square d]
  simp [e j l,a,t,l]

end Binary
end QIso.Supplement.Index
