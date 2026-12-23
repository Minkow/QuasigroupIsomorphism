import Quasigroup.PrimaryPart

/-! Addition bijects the product of the prime kernels with the whole group. The empty product covers annihilator one. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Primary
open Finset Glue
universe u v w
variable {n p m : ℕ} {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
variable (sq : Squarefree n) (kill : ∀ x : X, n • x = 0)

def total (n : ℕ) : ((i : Key n) → V i X) →+ X :=
  AddMonoidHom.mk' (fun f => ∑ i, (f i).val) (fun f g => by
    change ∑ i, ((f i).val + (g i).val) = _
    rw [sum_add_distrib])

theorem single (i : Key n) (x : V i X) : total n (Pi.single i x) = x.val := by
  change (∑ j, ((Pi.single i x : (k : Key n) → V k X) j).val) = _
  rw [sum_eq_single_of_mem i (mem_univ _),Pi.single_eq_same]
  intro j _ h
  rw [Pi.single_eq_of_ne h]
  rfl

include sq

theorem complement (i : Key n) : (field i).Coprime (n / field i) := by
  apply Nat.coprime_of_squarefree_mul
  rwa [Nat.mul_div_cancel' (divides i)]

theorem unique (x : (i : Key n) → V i X) (h : total n x = 0) : x = 0 := by
  funext i
  apply Subtype.ext
  apply coprime_zero (complement sq i) (killed i (x i))
  have a : (n / field i) • ∑ j ∈ univ.erase i, (x j).val = 0 := by
    rw [smul_sum]
    exact sum_eq_zero fun j hj => annihilate (killed j (x j))
      (Nat.dvd_div_of_mul_dvd ((apart (ne_of_mem_erase hj).symm).mul_dvd_of_dvd_of_dvd
        (divides i) (divides j)))
  change ∑ j, (x j).val = 0 at h
  rw [sum_erase_eq_sub (mem_univ i),h,zero_sub,smul_neg,neg_eq_zero] at a
  exact a

include kill

theorem spans : Function.Surjective (total (X := X) n) := by
  intro x
  rw [← AddMonoidHom.mem_range]
  by_contra h
  obtain ⟨p,b,y,a,z⟩ := Energy.escape _ sq (kill x) h
  by_cases u : p ∣ n
  · let i : Key n := ⟨p,Nat.mem_primeFactors.mpr ⟨b,u,sq.ne_zero⟩⟩
    exact z ⟨_,single i (⟨y,a⟩ : V i X)⟩
  have t := coprime_zero (b.coprime_iff_not_dvd.mpr u) a (kill y)
  exact z (t.symm ▸ (total n).range.zero_mem)

def join : ((i : Key n) → V i X) ≃+ X :=
  AddEquiv.ofBijective (total n) ⟨fun x y h => sub_eq_zero.mp
    (unique sq (x-y) (by rw [map_sub,h,sub_self])),spans sq kill⟩

end QIso.Primary

