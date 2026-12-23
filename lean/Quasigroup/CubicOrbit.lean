import Quasigroup.PlaneDouble

/-! Independent permutations of three rows give the cubic
bound, with no permutation of rows across distinct factors. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Planes
universe u v w z
variable {I : Type u} {K : Type v}

local notation "End" => AddMonoid.End
variable {M : Type z} [AddCommGroup M]
variable {A : Fin 3 × I → End M} {r : K → End M} {v : M} {a b : I} {p d : ℕ}

def rowPerm (σ : Fin 3 → Equiv.Perm I) : Equiv.Perm (Fin 3 × I) :=
  Equiv.prodCongrRight σ

def rowShift (c : Fin 3 × I → K) (a b : I) (x : Fin 3 → I) :=
  fun i => shift (fun j => c (i,j)) a b (x i)

theorem row_orbit {c : Fin 3 × I → K} (e : ∀ i, c (i,a) ≠ c (i,b)) :
    Function.Injective (fun x => c ∘ rowPerm (rowShift c a b x)) := by
  intro x y h
  funext i
  exact distinct (c := fun j => c (i,j)) (e i) (funext fun j => congrFun h (i,j))

def Rows (A : Fin 3 × I → End M) : Prop :=
  ∀ σ : Fin 3 → Equiv.Perm I, ∃ s : End M, Function.Injective s ∧
    ∀ i, A i*s = s*A (rowPerm σ i)

def RowScalar (A : Fin 3 × I → End M) (r : K → End M) : Prop :=
  ∀ σ : Fin 3 → Equiv.Perm I, ∃ s : End M, Function.Injective s ∧
    (∀ i, A i*s = s*A (rowPerm σ i)) ∧ ∀ k, Commute (r k) s

theorem Rows.odd (d : Rows A) : RowScalar A (sign M) := by
  intro σ
  obtain ⟨s,h,k⟩ := d σ
  exact ⟨s,h,k,fun i => by cases i <;> simp [Commute,sign]⟩

theorem Rows.even (d : Rows A) :
    RowScalar (fun i => dup (A i)) (hue (spin M)) := by
  intro σ
  obtain ⟨s,h,k⟩ := d σ
  refine ⟨dup s,?_,fun i => congrArg dup (k i),fun j => (Root.commutes (diag_comm s) j).symm⟩
  intro x y e
  exact Prod.ext (h (congrArg Prod.fst e)) (h (congrArg Prod.snd e))

theorem RowScalar.live (h : RowScalar A r) {c : Fin 3 × I → K}
    (e : At A r c v) (nz : v ≠ 0) (σ : Fin 3 → Equiv.Perm I) :
    ∃ w, At A r (c ∘ rowPerm σ) w ∧ w ≠ 0 := by
  obtain ⟨s,inj,t,u⟩ := h σ
  refine ⟨s v,fun i => ?_,fun z => nz (inj (z.trans (map_zero _).symm))⟩
  change (A i*s) v = (r (c (rowPerm σ i))*s) v
  rw [t,(u _).eq]
  exact congrArg s (e _)

theorem cubic [Fintype I] [Finite M] (h : Spectrum A r) (d : RowScalar A r)
    {p n : ℕ} (prime : p.Prime) (size : Nat.card M = p^n)
    (ne : ∀ i, A (i,a) v ≠ A (i,b) v)
    {c : Fin 3 × I → K} (e : At A r c v) : p^(Fintype.card I ^ 3) ≤ Nat.card M := by
  have nz : v ≠ 0 := fun t => ne 0 (by simp [t])
  have u i : c (i,a) ≠ c (i,b) := by
    intro q
    apply ne i
    rw [e,e,q]
  simpa only [Fintype.card_fun,Fintype.card_fin] using
    h.size (row_orbit u) prime size (fun x => d.live e nz (rowShift _ _ _ x))

end QIso.Planes
