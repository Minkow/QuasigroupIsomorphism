import Quasigroup.SyntheticVector

/-! Each direction defines a subgroup of translations. Distinct directions meet only in the identity. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Synthetic
open Finset Rank

variable {P : Space} {a b c d e f g u v w x y z : P.X} {S T : Finset P.X}
variable {h : Horizon P} {i j k l o r s t i' j' k' l' o' r' s' t' : Pt h}
  {p q : Dir h}
variable {F G J : Equiv.Perm (Pt h)}

namespace Vec
variable {U V W : Vec h}

theorem Parallel.zero (p : Dir h) : Parallel p 0 :=
  fun _ => on_left

theorem Parallel.add (u : Parallel p U) (v : Parallel p V) : Parallel p (U+V) :=
  Along.mul u v

theorem Parallel.neg (u : Parallel p U) : Parallel p (-U) :=
  Along.inv u

theorem Parallel.sub (u : Parallel p U) (v : Parallel p V) : Parallel p (U-V) := by
  rw [sub_eq_add_neg]
  exact u.add v.neg

theorem Parallel.unique (u : Parallel p U) (v : Parallel q U) (e : U ≠ 0) : p = q :=
  Along.unique u v ((act_inj h).ne e)

theorem Parallel.from_one (e : On i.val p.val (act U i).val) : Parallel p U := by
  by_cases n : i = act U i
  · rw [zero_of_fix n.symm]
    exact .zero _
  obtain ⟨q,t⟩ := some_dir U
  rw [(dir_at e n).unique (Along.at_of t n)]
  exact t

theorem Parallel.at_point (u : Parallel p U) (e : U ≠ 0) (i : Pt h) :
    At i (act U i) p :=
  Along.at_of u (fun t => e (zero_of_fix t.symm))

theorem exists_on (p : Dir h) : ∃ U : Vec h, Parallel p U ∧ U ≠ 0 := by
  obtain ⟨x,t⟩ := h.proper.2.2
  let i : Pt h := ⟨x,t⟩
  obtain ⟨j,n,e⟩ := third_pt i p
  obtain ⟨T,v,a⟩ := reaches (dir_at e n)
  refine ⟨Additive.ofMul T,a,?_⟩
  intro k
  have m : T = 1 := congrArg Additive.toMul k
  rw [m] at v
  exact n v

theorem transversal (p : Dir h) :
    ∃ (q : Dir h) (U : Vec h), p ≠ q ∧ Parallel q U ∧ U ≠ 0 := by
  obtain ⟨T,q,n,e,m⟩ := different p
  exact ⟨q,Additive.ofMul T,n,e,fun w => m (congrArg act w)⟩

instance nonzero (h : Horizon P) : Nontrivial (Vec h) := by
  obtain ⟨x,t⟩ := h.proper.1
  obtain ⟨U,_,n⟩ := exists_on (h := h) ⟨x,t⟩
  exact ⟨U,0,n⟩

end Vec

end QIso.Geometry.Synthetic

