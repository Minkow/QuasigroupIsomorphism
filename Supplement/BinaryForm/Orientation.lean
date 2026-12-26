import Supplement.ClassicalForms

/-!
# An orientation argument for a nonsingular binary quadratic form

Choose coordinates in which the form is x² + cxy + dy² with c nonzero.
Isometries change the upper triangular bilinear refinement by a multiple
of its alternating part. These changes compose commutatively. In
particular the argument still detects orientation in characteristic two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.BinaryForm
open Subgroup Module
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]

def upper (c d : K) (x y : K × K) : K := x.1*y.1+c*x.1*y.2+d*x.2*y.2

variable {c d : K}

def e (K : Type v) [Field K] : K × K := (1,0)
def f (K : Type v) [Field K] : K × K := (0,1)

theorem entries (A : (K × K) ≃ₗ[K] (K × K)) (v : K × K) :
    A v = v.1 • A (e K) + v.2 • A (f K) := by
  rw [←map_smul,←map_smul,←map_add]
  simp [e,f,Prod.smul_mk,Prod.mk_add_mk]

theorem expand (c d : K) (A : (K × K) ≃ₗ[K] (K × K)) (v w : K × K) :
    upper c d (A v) (A w) =
      v.1*w.1*upper c d (A (e K)) (A (e K)) + v.2*w.2*upper c d (A (f K)) (A (f K)) +
      v.1*w.2*upper c d (A (e K)) (A (f K)) + v.2*w.1*upper c d (A (f K)) (A (e K)) := by
  rw [entries A v,entries A w]
  simp only [upper,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem change_of_form (nz : c ≠ 0) (A : (K × K) ≃ₗ[K] (K × K))
    (k : ∀ x, upper c d (A x) (A x) = upper c d x x) :
    ∃ t, ∀ x y, upper c d (A x) (A y) =
      upper c d x y + t*(upper c d x y - upper c d y x) := by
  have m := k (e K + f K)
  rw [expand] at m
  have l : upper c d (A (e K)) (A (f K)) + upper c d (A (f K)) (A (e K)) = c := by
    rw [k,k] at m
    simp only [e,f,Prod.fst_add,Prod.snd_add,zero_add,add_zero,one_mul] at m
    unfold upper at m ⊢
    unfold e f
    dsimp at m ⊢
    linear_combination m
  let t := -(upper c d (A (f K)) (A (e K)))/c
  have p : upper c d (A (f K)) (A (e K)) = -t*c := by
    unfold t; rw [neg_div,neg_neg,div_mul_cancel₀ _ nz]
  have q : upper c d (A (e K)) (A (f K)) = c+t*c := by
    rw [p] at l
    linear_combination l
  refine ⟨t,fun x y => ?_⟩
  rw [expand,k,k,q,p]
  simp only [upper,e,f]
  ring

theorem commute_change (nz : c ≠ 0) (A B : (K × K) ≃ₗ[K] (K × K))
    (a : ∀ x, upper c d (A x) (A x) = upper c d x x)
    (b : ∀ x, upper c d (B x) (B x) = upper c d x x) (x y : K × K) :
    upper c d (A (B x)) (A (B y)) = upper c d (B (A x)) (B (A y)) := by
  obtain ⟨r,g⟩ := change_of_form nz A a
  obtain ⟨s,h⟩ := change_of_form nz B b
  rw [g,h (A x) (A y),g x y,g y x,h x y,h y x]
  ring

theorem column {a b x y : K} (nz : c ≠ 0)
    (u : upper c d (a,b) (a,b) = 1) (v : upper c d (a,b) (x,y) = c)
    (w : upper c d (x,y) (a,b) = 0) : x = -d*b ∧ y = a+c*b := by
  simp only [upper] at u v w
  have z : a*y-b*x = 1 := by
    apply mul_left_cancel₀ nz
    linear_combination v - w
  constructor
  · linear_combination a*w - d*b*z - x*u
  linear_combination b*w + (a+c*b)*z - y*u

def act (c d : K) (u v : K × K) : K × K :=
  (u.1*v.1-d*u.2*v.2,u.2*v.1+(u.1+c*u.2)*v.2)

theorem shape (nz : c ≠ 0) (A : (K × K) ≃ₗ[K] (K × K))
    (k : ∀ x y, upper c d (A x) (A y) = upper c d x y) (v : K × K) :
    A v = act c d (A (e K)) v := by
  have t := column (a := (A (e K)).1) (b := (A (e K)).2)
    (x := (A (f K)).1) (y := (A (f K)).2) (d := d) nz
    ((k (e K) (e K)).trans (by simp [e,upper]))
    ((k (e K) (f K)).trans (by simp [e,f,upper]))
    ((k (f K) (e K)).trans (by simp [e,f,upper]))
  rw [entries A v]
  apply Prod.ext <;>
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,act,t.1,t.2]
    <;> ring

theorem abelian (nz : c ≠ 0) (A B : (K × K) ≃ₗ[K] (K × K))
    (a : ∀ x y, upper c d (A x) (A y) = upper c d x y)
    (b : ∀ x y, upper c d (B x) (B y) = upper c d x y) (x : K × K) :
    A (B x) = B (A x) := by
  rw [shape nz A a,shape nz B b x,shape nz B b (A x),shape nz A a x]
  apply Prod.ext <;> simp only [act] <;> ring

end QIso.Supplement.BinaryForm
