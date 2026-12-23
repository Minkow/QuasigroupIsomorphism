import Quasigroup.PlaneScanDown

/-! For a faithful null filter, enough pairs are always obtained before the residual dimension falls below five. The empty chart succeeds without a vector search. -/
set_option autoImplicit false
namespace QIso.PlaneScan
open CyclicScan Short Module FlagScan Schreier
universe u v w
open CyclicField FormScan
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    (S : List G) (D : Data G X)
set_option maxHeartbeats 720000
variable (B : FormScan.Table D.V) (U : D.V → D.V)
open Parabolic
variable {Y Z : Type v} [AddCommGroup Y] [AddCommGroup Z]
    {K : Type v} [Field K] [Module K Y] [Module K Z] {ρ : G →* AddAut Y}
    (M : Data.Model D Y K ρ) (c : K) (O : Polar.Model K Z)
    (j : Z →+ D.V) (L : List D.V) {n : ℕ}
variable {D B U M c O j L} {x y : Z} (g : Good O x y)

variable [Finite K] [Finite Z]

theorem produce (h : View D B M c O j L) (s : Sound D U O j) (a : Enough D U O j)
    (r : n ≤ (finrank K Z - 3)/2) : ∃ R, peel D B U n L = some R := by
  induction n generalizing Z L with
  | zero => exact ⟨_,rfl⟩
  | succ n ih =>
    obtain ⟨z,m⟩ := h.can_pick a (by omega)
    obtain ⟨u,v,b,rfl⟩ := h.picked s m
    have rem : n ≤ (finrank K b.norm.part.rest - 3)/2 := by
      rw [b.norm.rank] at r
      omega
    obtain ⟨R,e⟩ := ih (restrict b h) (Sound.lower b s) (Enough.lower b a) rem
    exact ⟨appendPair D B (j u) (j v) R,by simp [peel,m,e]⟩

theorem append_length (u v : D.V) (R : Points D) :
    (appendPair D B u v R).length = D.q^2 * R.length := by
  have t (L : List D.V) (a : D.V) :
      (L.flatMap fun b => R.map fun z => (D.mul a u + D.mul b v + z.1,
          D.mul a (D.mul b (B v u)) + z.2)).length = L.length * R.length := by
    induction L with
    | nil => simp
    | cons b L ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,add_mul,one_mul,add_comm]
  rw [appendPair,List.length_flatMap]
  simp only [t,List.map_const',List.sum_replicate,smul_eq_mul,Data.keys,List.length_map,
    Data.q,sq,mul_assoc]

end QIso.PlaneScan

