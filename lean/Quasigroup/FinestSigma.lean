import Quasigroup.FinestConstituent

/-! Put the blocks of several constituents on a single permutation domain, including distinct copies of repeated constituents. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Finest
open Module CyclicScan Subgroup
universe u v w
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
  {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]

open Tensor Tensor.Problem Clifford
variable {I : Type u}

variable (F : I → Constituent G p)

abbrev Labels := Σ i, (F i).layout.I

def combined : G →* Equiv.Perm (Labels F) where
  toFun g := Equiv.sigmaCongrRight fun i => (F i).layout.perm g
  map_one' := by
    apply Equiv.ext
    rintro ⟨i,j⟩
    change @Sigma.mk I (fun i => (F i).layout.I) i ((F i).layout.perm 1 j) = @Sigma.mk I (fun i => (F i).layout.I) i j
    rw [map_one,Equiv.Perm.one_apply]
  map_mul' g h := by
    apply Equiv.ext
    rintro ⟨i,j⟩
    change @Sigma.mk I (fun i => (F i).layout.I) i ((F i).layout.perm (g*h) j) =
      @Sigma.mk I (fun i => (F i).layout.I) i ((F i).layout.perm g ((F i).layout.perm h j))
    rw [map_mul,Equiv.Perm.mul_apply]

theorem subkernel (i : I) : (combined F).ker ≤ (F i).layout.perm.ker := by
  intro x hx
  apply MonoidHom.mem_ker.mpr
  ext j
  have h := DFunLike.congr_fun (MonoidHom.mem_ker.mp hx) (@Sigma.mk I (fun i => (F i).layout.I) i j)
  have inj : Function.Injective (@Sigma.mk I (fun i => (F i).layout.I) i) := sigma_mk_injective
  exact inj h

theorem included (t : Labels F) : (combined F).ker ≤ (F t.fst).layout.stabilizer t.snd :=
  (subkernel F _).trans ((F t.fst).layout.kernel_le _)

variable [Finite G]

def system (faith : Faithful F) : Family.{u,u,u} G (Labels F) p where
  act := combined F
  Q t := (F t.fst).layout.row t.snd
  stab t := (F t.fst).layout.stabilizer t.snd
  inside := included F
  action t := (F t.fst).layout.representation t.snd
  onto t := (F t.fst).layout.full t.snd
  separate x y h := by
    apply Subtype.ext
    apply faith
    intro i z
    exact (F i).layout.detects x y z
      (fun j => included F ⟨i,j⟩ x.property)
      (fun j => included F ⟨i,j⟩ y.property) (fun j => h ⟨i,j⟩)
  pos t := (F t.fst).layout.positive _
  irr t := (F t.fst).layout.irreducible (F t.fst).irr _
  prim t := (F t.fst).layout.primitive (F t.fst).irr (F t.fst).finest _

theorem volume [Fintype I] (faith : Faithful F) :
    ∑ i, ((system F faith).Q i).a = ∑ i, (F i).size := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (F i).layout.dimension

end QIso.Finest

