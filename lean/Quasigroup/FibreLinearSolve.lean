import Quasigroup.FibreLinearAxes

/-! Instantiate the dense solver for the boundary map. Zero-width blocks, dependent rows and the zero map are allowed. The returned list spans the whole kernel. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLinear
open Module Gluing FlagScan Elimination Finset
universe u v w
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 14000
variable {p : ℕ} [Fact p.Prime] {I : Type u} {J : Type v}
    {E : I → Type w} [∀ i, AddCommGroup (E i)] [∀ i, Module (ZMod p) (E i)]
    {strip : J → Finset I}

variable [Fintype I] [Fintype J] [∀ i, Finite (E i)] (B : Rows (ZMod p) E strip)

def inputs (E : I → Type*) [∀ i, Finite (E i)] := fun i => deck (E i)

def matrix (d : Space B.D) :=
  (blocks (axes (outputs B) p) [()] (fun _ => B.boundary) (fun _ => d)).map
    (Dense.store (axes (inputs E) p))

def solve (d : Space B.D) :=
  solution (axes (inputs E) p) (axes (outputs B) p) [()] (fun _ => B.boundary) (fun _ => d)

theorem found {d : Space B.D} (h : ∃ x, B.boundary x = d) :
    B.boundary (solve B d) = d := by
  obtain ⟨x,hx⟩ := h
  exact solution_ok (axes (inputs E) p) (axes (outputs B) p) [()]
    (fun _ => B.boundary) (fun _ => d) ⟨x,fun _ _ => hx⟩ () List.mem_cons_self

theorem empty_iff (d : Space B.D) :
    Dense.solve (matrix B d) = none ↔ ¬∃ x, B.boundary x = d := by
  rw [matrix,Dense.failure]
  simp only [block_iff,List.forall_mem_singleton]

def directions :=
  spanningList (axes (inputs E) p) (axes (outputs B) p) [()] (fun _ => B.boundary)

theorem count : (directions B).length = width (inputs E) :=
  spanning_count (axes (inputs E) p) (axes (outputs B) p) _ _

theorem rows (d : Space B.D) : (matrix B d).length = width (outputs B) := by
  rw [matrix,List.length_map,block_count,List.length_singleton,one_mul]

theorem spans : Submodule.span (ZMod p) {x | x ∈ directions B} = LinearMap.ker B.boundary := by
  ext x
  rw [directions,spanning_iff,LinearMap.mem_ker,List.forall_mem_singleton]

end QIso.FibreLinear

