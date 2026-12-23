import Quasigroup.HyperbolicPlaneSign

/-! The order-three plane and its inverse transpose on the opposite half. These identities use the same coordinate relabeling. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}
variable {P : Subgroup (Aut I K)} {d : Bool}
open Matrix Planes Planes.PlanarSL
variable [DecidableEq I] {D : Type w} [Fintype D] [DecidableEq D]
    (s : Shape K) (e : I ≃ Fin 2 × D) (j a : D)

local notation "T" => actOn s e j (cycle K)
local notation "i₀" => e.symm (0,j)
local notation "i₁" => e.symm (1,j)

theorem cycle_pos_zero : T (pos K i₀) = pos K i₁ := by
  rw [actOn_pos,pos]
  congr 1
  funext i
  obtain ⟨⟨l,b⟩,rfl⟩ := e.symm.surjective i
  by_cases t : b = j
  · subst b
    fin_cases l <;> simp [entries,cycle]
  simp [entries,t]

theorem cycle_pos_one : T (pos K i₁) = -pos K i₀ - pos K i₁ := by
  rw [actOn_pos,pos,pos]
  apply Prod.ext
  · funext i
    obtain ⟨⟨l,b⟩,rfl⟩ := e.symm.surjective i
    by_cases t : b = j
    · subst b
      fin_cases l <;> simp [entries,cycle,high]
    simp [entries,t,high]
  simp [high]

theorem cycle_neg_zero : T (neg K i₀) = -neg K i₀ + neg K i₁ := by
  apply actOn_neg s e j j (cycle K) 0
  intro z
  rw [s.add_form,form_neg,neg_read,neg_read,actOn_read,actOn_read,if_pos rfl]
  simp [mulVec,dotProduct,Fin.sum_univ_two,cycle]

theorem cycle_neg_one : T (neg K i₁) = -neg K i₀ := by
  apply actOn_neg s e j j (cycle K) 1
  intro z
  rw [form_neg,neg_read,actOn_read,if_pos rfl]
  simp [mulVec,dotProduct,Fin.sum_univ_two,cycle]

end QIso.Hyperbolic

