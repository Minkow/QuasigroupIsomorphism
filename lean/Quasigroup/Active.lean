import Quasigroup.Forcing
import Quasigroup.Merge

/-! One row on its actual slots. Forcing is a property of the
homogeneous row group and controls every translate of that group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active
open Subgroup
universe u v w a b
variable {I : Type u} {K : I → Type v} {M : I → Type w}
    [∀ i, Group (K i)] [∀ i, Group (M i)]
    {L : Subgroup (∀ i, K i)} {o : I}

def project (L : Subgroup (∀ i, K i)) (i : I) : L →* K i :=
  (Pi.evalMonoidHom K i).comp L.subtype

def Subdirect (L : Subgroup (∀ i, K i)) :=
  ∀ i, Function.Surjective (project L i)

def Only (L : Subgroup (∀ i, K i)) (o : I) :=
  ∀ x ∈ L, (∀ i, i ≠ o → x i = 1) → x = 1

def product (π : ∀ i, K i →* M i) : (∀ i, K i) →* (∀ i, M i) where
  toFun x i := π i (x i)
  map_one' := funext fun i => map_one (π i)
  map_mul' x y := funext fun i => map_mul (π i) (x i) (y i)

theorem product_surj {π : ∀ i, K i →* M i} (h : ∀ i, Function.Surjective (π i)) :
    Function.Surjective (product π) := by
  intro y
  choose x e using fun i => h i (y i)
  exact ⟨x,funext e⟩

namespace Only
variable (r : Only L o)
include r

theorem coset_unique {a x y : ∀ i, K i} (hx : x ∈ coset a L) (hy : y ∈ coset a L)
    (same : ∀ i, i ≠ o → x i = y i) : x = y := by
  have h := L.mul_mem (L.inv_mem (show a⁻¹*x ∈ L from hx)) (show a⁻¹*y ∈ L from hy)
  rw [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] at h
  exact inv_mul_eq_one.mp (r _ h (fun i ne => by simp [same i ne]))

theorem restrict {N : Subgroup (∀ i, M i)} (π : ∀ i, M i →* K i)
    (inj : ∀ i, Function.Injective (π i)) (le : N ≤ L.comap (product π)) :
    Only N o := by
  intro x hx single
  have e := r (product π x) (le hx) (fun i hi => by
    change π i (x i) = 1
    rw [single i hi,map_one])
  exact funext fun i => inj i ((congrFun e i).trans (map_one (π i)).symm)

variable [Finite I] [∀ i, Finite (K i)]

theorem selected (onto : Subdirect L) (p : ℕ) {x : ∀ i, K i} (hx : x ∈ L)
    (h : ∀ i, i ≠ o → x i ∈ Socle.selected p (K i)) :
    x o ∈ Socle.selected p (K o) := by
  let π : ∀ i : {i // i ≠ o}, L →* K i.val := fun i => project L i.val
  have sep (a : L) (e : ∀ i, π i a = 1) : a = 1 :=
    Subtype.ext (r _ a.property (fun i hi => e ⟨i,hi⟩))
  have w := Socle.coarse π (fun i => onto i.val) sep p (project L o) (onto o) 1 ⟨x,hx⟩
    (fun i => by rw [map_one,inv_one,one_mul]; exact h i.val i.property)
  rw [map_one,inv_one,one_mul] at w
  exact w

theorem coarse (onto : Subdirect L) (p : ℕ) (π : ∀ i, K i →* M i)
    (ker : ∀ i, (π i).ker = Socle.selected p (K i)) :
    Only (L.map (product π)) o := by
  rintro _ ⟨x,hx,rfl⟩ h
  have e (i : I) : π i (x i) = 1 ↔ x i ∈ Socle.selected p (K i) := by
    rw [← ker,MonoidHom.mem_ker]
  funext i
  by_cases hi : i = o
  · subst i
    exact (e _).mpr (r.selected onto p hx (fun j ne => (e j).mp (h j ne)))
  exact h i hi

end Only
end QIso.Glue.Active
