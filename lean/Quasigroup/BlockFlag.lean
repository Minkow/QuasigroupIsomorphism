import Quasigroup.PrependBlock

/-! Coordinates of an upper triangular map on a finite block
flag. Each block may have a different dimension. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.FlagLift
open Gluing Gluing.Patch Tensor BlockTest
universe u v w t d i
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
    {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    {W : Type w} [AddCommGroup W] [DistribMulAction G W]

variable {n : ℕ} {A : Fin (n+1) → Type t} [∀ j, AddCommGroup (A j)]
    [∀ j, DistribMulAction G (A j)]

def Upper {m : ℕ} {D : Fin m → Type*} [∀ j, AddCommGroup (D j)]
    [∀ j, DistribMulAction G (D j)] (g : G) (f : (∀ j, D j) → (∀ j, D j)) :=
  ∀ i x, (∀ j, i < j → x j = 0) → f x i = g • x i

def pack (A : Fin (n+1) → Type t) [∀ j, AddCommGroup (A j)] :
    A 0 × (∀ j : Fin n, A j.succ) ≃+ (∀ i, A i) where
  __ := Fin.consEquiv A
  map_add' := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    funext i
    cases i using Fin.cases <;> simp

theorem at_head (x : A 0) (y : ∀ j : Fin n, A j.succ) :
    pack A (x,y) 0 = x := Fin.cons_zero (α := A) x y

theorem at_tail (x : A 0) (y : ∀ j : Fin n, A j.succ) (i : Fin n) :
    pack A (x,y) i.succ = y i := Fin.cons_succ (α := A) x y i

theorem pack_act (g : G) (a : A 0) (b : ∀ j : Fin n, A j.succ) :
    g • pack A (a,b) = pack A (g • a,g • b) := by
  funext i
  cases i using Fin.cases <;> simp only [Pi.smul_apply,at_head,at_tail]

variable {g : G} {f : AddMonoid.End (∀ i, A i)}

theorem Upper.on_first (h : Upper g f) (a : A 0) :
    f (pack A (a,0)) = pack A (g • a,0) := by
  have z (j : Fin (n+1)) (t : 0 < j) : pack A (a,0) j = 0 := by
    cases j using Fin.cases with
    | zero => exact (lt_irrefl _ t).elim
    | succ i => exact at_tail _ _ _
  funext j
  rw [h j _ (fun k hk => z k (lt_of_le_of_lt (Fin.zero_le j) hk))]
  cases j using Fin.cases with
  | zero => rw [at_head,at_head]
  | succ i => rw [at_tail,at_tail,Pi.zero_apply,smul_zero]

theorem Upper.prepend {T : (∀ i : Fin n, A i.succ) ≃+ (∀ i : Fin n, A i.succ)}
    (h : Upper (1 : G) T) (L : (∀ i : Fin n, A i.succ) →+ A 0) :
    Upper (1 : G) (FlagLift.prepend (pack A) T L) := by
  intro i x hx
  obtain ⟨⟨a,b⟩,rfl⟩ := (pack A).surjective x
  rw [prepend_apply]
  cases i using Fin.cases with
  | zero =>
    have z : b = 0 := funext fun j => (at_tail a b j).symm.trans (hx j.succ (Fin.succ_pos j))
    rw [at_head,at_head,z,map_zero,sub_zero,one_smul]
  | succ i =>
    rw [at_tail,at_tail]
    exact h _ _ (fun j h => (at_tail _ _ _).symm.trans (hx j.succ (Fin.succ_lt_succ_iff.mpr h)))

end QIso.FlagLift
