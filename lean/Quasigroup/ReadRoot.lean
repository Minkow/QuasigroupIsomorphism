import Quasigroup.TraceRefine

/-! Read a root from a degree-one polynomial using two coefficients. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FieldRoot
open Polynomial Module
universe u v w
variable {K : Type u} [Field K]
variable [Finite K] {F : Type v} [Field F] [Algebra F K]

def read (f : K[X]) := -eval 0 f / f.leadingCoeff

theorem single {f : K[X]} (h : live f) (unique : ∀ x y, f.IsRoot x → f.IsRoot y → x = y) :
    f.IsRoot (read f) := by
  obtain ⟨x,hx⟩ := h.1.exists.mp h.2
  have roots : f.roots = {x} := by
    apply (Multiset.Nodup.ext h.1.distinct (Multiset.nodup_singleton _)).mpr
    intro y
    rw [Multiset.mem_singleton,mem_roots h.1.ne]
    exact ⟨fun hy => unique _ _ hy hx,fun eq => eq.symm ▸ hx⟩
  have form := eq_prod_roots_of_splits_id h.1.split
  rw [roots,Multiset.map_singleton,Multiset.prod_singleton] at form
  have e := congrArg (eval (0:K)) form
  rw [eval_mul,eval_C,eval_sub,eval_X,eval_C,zero_sub,mul_neg] at e
  have r : read f = x := by
    rw [read,e,neg_neg,mul_comm,mul_div_cancel_right₀ _ (leadingCoeff_ne_zero.mpr h.1.ne)]
  rw [r]
  exact hx

variable [Finite F] [Algebra.IsSeparable F K] {ι : Type w} [Fintype ι]
    (b : Basis ι F K)

def directions : List K := Finset.univ.toList.map b

def scalars (F : Type v) [Finite F] : List F :=
  letI := Fintype.ofFinite F
  Finset.univ.toList

omit [Finite K] [Algebra.IsSeparable F K] in
theorem length : (directions b).length * (scalars F).length = Fintype.card ι * Nat.card F := by
  letI := Fintype.ofFinite F
  simp [directions,scalars,Nat.card_eq_fintype_card]

omit [Field F] in
theorem all (c : F) : c ∈ scalars F := by
  letI := Fintype.ofFinite F
  simp [scalars]

def select (f : K[X]) := read (refineAll (scalars F) (directions b) f)

theorem selected {f : K[X]} (h : live f) : f.IsRoot (select b f) := by
  have p := preserved (scalars F) all (directions b) h
  refine previous (scalars F) (directions b) f (single p ?_)
  intro x y hx hy
  exact separate b x y (fun i => agree (scalars F) (directions b) f hx hy (b i)
    (List.mem_map.mpr ⟨i,by simp,rfl⟩))

def solve (f : K[X]) : Option K :=
  if f = 0 then some 0
  else if 0 < (start f).natDegree then some (select b (start f)) else none

theorem correct (f : K[X]) : match solve b f with
    | none => ¬∃ x, f.IsRoot x
    | some x => f.IsRoot x := by
  by_cases e : f = 0
  · rw [solve,if_pos e]
    simp [e,IsRoot]
  rw [solve,if_neg e]
  by_cases t : 0 < (start f).natDegree
  · rw [if_pos t]
    exact (start_root f _).mp (selected b ⟨start_inside _,t⟩)
  rw [if_neg t]
  rintro ⟨x,hx⟩
  exact t ((start_inside f).exists.mpr ⟨x,(start_root f x).mpr hx⟩)

end QIso.FieldRoot
