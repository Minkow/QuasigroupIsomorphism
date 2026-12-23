import Quasigroup.FormScanCases

/-! A generator must move the chosen cyclic vector. If all generators fixed it, its line would be a proper nonzero invariant additive subgroup. -/
set_option autoImplicit false
namespace QIso.RefineScan
open CyclicScan Short Module FlagScan Schreier
universe u v w
open Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction
variable {p : ℕ} [Fact p.Prime] {Q : Problem.{u,u,u} p} {N : Subgroup Q.Marginal}
    (T : Realization N)
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
open Clifford.Embedded Trim
variable (S : List N) (gen : groupOf S = ⊤) (D : CyclicField.Data N Q.X)
    (M : CyclicField.Data.Model D T.E.U T.K T.E.act) (P : T.Split)

include M P

theorem simple : Simple N D.V := by
  letI := DistribMulAction.compHom T.E.U T.E.act
  intro x hx U st i z
  have hn := (map_ne_zero_iff M.e M.e.injective).mpr hx
  have sub (g : N) (y : T.E.U) (h : y ∈ U.map M.e.toAddMonoidHom) :
      g • y ∈ U.map M.e.toAddMonoidHom := by
    obtain ⟨v,m,rfl⟩ := h
    exact ⟨g • v,st g v m,M.equivariant g v⟩
  obtain ⟨w,t,e⟩ := CyclicField.reference T P _ hn _ sub ⟨x,i,rfl⟩ (M.e z)
  exact M.e.injective e ▸ t

include gen in
theorem exists_move (r : 2 ≤ T.rank) : ∃ g ∈ S, g • D.unit ≠ D.unit := by
  by_contra! h
  have sub : groupOf S ≤ MulAction.stabilizer N D.unit :=
    (Subgroup.closure_le _).mpr (fun _ m => h _ m)
  letI := DistribMulAction.compHom T.E.U T.E.act
  let x := M.e D.unit
  have a (g : N) : T.E.act g x = x := (M.equivariant g _).symm.trans
    (congrArg M.e (show g • D.unit = D.unit from sub (gen.ge (Subgroup.mem_top g))))
  have ne : x ≠ 0 := (map_ne_zero_iff M.e M.e.injective).mpr (KeySpace.unit_ne D M)
  let L := Submodule.span T.K ({x} : Set T.E.U)
  have stable (g : N) (y : T.E.U) (t : y ∈ L) : g • y ∈ L := by
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp t
    exact Submodule.mem_span_singleton.mpr ⟨c,(T.overK g c x).trans
      (congrArg (c • ·) (a g)) |>.symm⟩
  have e : L = ⊤ := top_unique (fun y _ =>
    CyclicField.reference T P x ne L.toAddSubgroup stable
      (Submodule.subset_span (Set.mem_singleton _)) y)
  have d : finrank T.K L = 1 := finrank_span_singleton ne
  rw [e,finrank_top] at d
  exact (by decide : ¬2 ≤ 1) (r.trans_eq d)

end QIso.RefineScan

