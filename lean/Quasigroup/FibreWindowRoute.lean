import Quasigroup.FibreWindowPart

/-! A failed transporter search rules out every lift in the input coset. A successful search gives a single shift for the subsequent color test. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreWindow
open Glue Glue.Active Gluing Equiv Short Schreier Finset
universe u
variable {I J H G : Type u} [Group H] [Group G] {π : H →* G}
    {p : ℕ} [Fact p.Prime] {E : I → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module (ZMod p) (E i)] {N : Kernel E π} {strip : J → Finset I}
    {L : Rows (ZMod p) E strip} (U : Laws N L) (S : Slots N p)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000

variable [DecidableEq I] {d : ℕ} {R : Finset I}
open FibreArchive

variable [Finite I] (P : Lift π) (T : List π.range) (i : Index I d)

variable (r : π.range) (j : Index I d)

def route : Option H := by
  letI := action S d
  exact (Position.locate (P.pull T) i ((P.up r)⁻¹ • j)).map fun x => P.up r * x

theorem found {u : H} (h : route S P T i r j = some u) :
    π.rangeRestrict u ∈ coset r (groupOf T) ∧ j.val.image (S.back u) = i.val := by
  letI := action S d
  obtain ⟨x,e,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨t,m⟩ := Position.found (P.pull T) e
  rw [P.exact_pull] at t
  constructor
  · rw [map_mul,P.right]
    exact mem_coset.mpr ⟨_,t,rfl⟩
  rw [←moves,mul_smul,m,smul_inv_smul]

theorem missed (h : route S P T i r j = none) (x : H)
    (m : π.rangeRestrict x ∈ coset r (groupOf T)) :
    j.val.image (S.back x) ≠ i.val := by
  letI := action S d
  intro t
  have e : Position.locate (P.pull T) i ((P.up r)⁻¹ • j) = none := Option.map_eq_none_iff.mp h
  apply (Position.missed (P.pull T)).mp e
  refine ⟨(P.up r)⁻¹ * x,?_,?_⟩
  · rw [P.exact_pull,Subgroup.mem_comap,map_mul,map_inv,P.right]
    exact m
  rw [mul_smul,(moves S x i j).mpr t]

end QIso.FibreWindow

