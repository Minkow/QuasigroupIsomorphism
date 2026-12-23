import Quasigroup.FlagScanFast

/-! Use the computed permutations and actual stabilizer maps to build a faithful family of primitive blocks. All component multiplicities are kept. -/
set_option autoImplicit false
namespace QIso.FlagScan
open Module Submodule CyclicScan Short Finest Gluing Tensor
universe u
variable {p : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V]
  {G : Type u} [Group G] [DistribMulAction G V]
  {D : Submodule (ZMod p) V} (h : InvariantUnder G D.toAddSubgroup)
set_option maxHeartbeats 490000

open Clifford
namespace System
variable {I : Type u} (B : I → Constituent G p)
    (D : ∀ i, Layout p G (B i).V) (E : ∀ i, Visible (D i))
abbrev Tags := Σ i, (D i).I

def across : G →* Equiv.Perm (Tags B D) where
  toFun g := Equiv.sigmaCongrRight fun i => (E i).motion g
  map_one' := by
    apply Equiv.ext
    rintro ⟨i,t⟩
    change @Sigma.mk I (fun j => (D j).I) i ((E i).motion 1 t) =
      @Sigma.mk I (fun j => (D j).I) i t
    rw [map_one,Equiv.Perm.one_apply]
  map_mul' g h := by
    apply Equiv.ext
    rintro ⟨i,t⟩
    change @Sigma.mk I (fun j => (D j).I) i ((E i).motion (g*h) t) =
      @Sigma.mk I (fun j => (D j).I) i ((E i).motion g ((E i).motion h t))
    rw [map_mul,Equiv.Perm.mul_apply]

theorem at_tag (t : Tags B D) (g : G) :
    across B D E g t = t ↔ g ∈ (D t.fst).stabilizer t.snd := by
  rcases t with ⟨i,j⟩
  change @Sigma.mk I (fun k => (D k).I) i ((E i).motion g j) =
    @Sigma.mk I (fun k => (D k).I) i j ↔ (D i).perm g j = j
  rw [(E i).motion_eq]
  exact (show Function.Injective (@Sigma.mk I (fun k => (D k).I) i)
    from sigma_mk_injective).eq_iff

theorem included (t : Tags B D) : (across B D E).ker ≤ (D t.fst).stabilizer t.snd :=
  fun g m => (at_tag B D E t g).mp (DFunLike.congr_fun (MonoidHom.mem_ker.mp m) t)

variable [Finite G] (faith : Faithful B) (best : ∀ i, (D i).Finest)

def family : Family.{u,u,u} G (Tags B D) p where
  act := across B D E
  stab t := (D t.fst).stabilizer t.snd
  inside := included B D E
  Q t := Local.row (D t.fst) t.snd
  action t := (E t.fst).fast t.snd
  onto t := by rw [Visible.fast_eq]; exact Local.onto (D t.fst) t.snd
  separate x y eq := by
    apply Subtype.ext
    apply faith
    intro i v
    apply (D i).coord.injective
    funext j
    exact Visible.detects _ _ _ (included B D E ⟨i,j⟩ x.property)
      (included B D E ⟨i,j⟩ y.property) (by simpa only [Visible.fast_eq] using eq ⟨i,j⟩) v
  pos t := (D t.fst).positive t.snd
  irr t := by rw [Local.row_eq]; exact (D t.fst).irreducible (B t.fst).irr _
  prim t := by rw [Local.row_eq]; exact (D t.fst).primitive (B t.fst).irr (best t.fst) _

theorem volume [Fintype I] :
    ∑ t, ((family B D E faith best).Q t).a = ∑ i, (B i).size := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl (fun i _ => (D i).dimension)

end System

end QIso.FlagScan

