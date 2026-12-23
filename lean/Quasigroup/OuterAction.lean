import Quasigroup.SocleProduct

/-!
# Descending the conjugation action to the simple coordinates

The subgroup fixing every coordinate acts on each simple quotient.
The only classification input at this step is made explicit by
`Schreier`. No bound on the order of an outer group is used.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Factors
open Subgroup Diagonal Coordinate Equiv Finset
universe u v w
variable {U G : Type u} [Group U] [Group G]

abbrev inners (U : Type u) [Group U] := (MulAut.conj : U →* MulAut U).range

instance inners_normal (U : Type u) [Group U] : (inners U).Normal := by
  constructor
  rintro _ ⟨x,rfl⟩ e
  refine ⟨e x,?_⟩
  apply MulEquiv.ext
  intro y
  simp only [MulAut.conj_apply,MulAut.mul_apply,map_mul,map_inv,MulAut.apply_inv_self]

abbrev Out (U : Type u) [Group U] := MulAut U ⧸ inners U

def Schreier := ∀ (U : Type u) [Group U] [Finite U] [IsSimpleGroup U],
  Nonabelian U → IsSolvable (Out U)

theorem soluble_coordinates {I : Type v} {F : I → Type w} [∀ i, Group (F i)]
    [∀ i, IsSolvable (F i)] (S : Finset I) (f : ∀ i, G →* F i)
    (faithful : ∀ g, (∀ i ∈ S, f i g = 1) → g = 1) : IsSolvable G := by
  induction S using Finset.induction_on generalizing G with
  | empty =>
    haveI : Subsingleton G := ⟨fun a b =>
      (faithful a (by simp)).trans (faithful b (by simp)).symm⟩
    infer_instance
  | @insert i S _ ih =>
    haveI := ih (fun j => (f j).comp (f i).ker.subtype) (by
      intro x hx
      apply Subtype.ext
      apply faithful
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact x.property
      · exact hx j hj)
    apply solvable_of_ker_le_range (f i).ker.subtype (f i)
    rw [range_subtype]

theorem soluble_pi {I : Type v} [Fintype I] {F : I → Type u} [∀ i, Group (F i)]
    [∀ i, IsSolvable (F i)] : IsSolvable (∀ i, F i) :=
  soluble_coordinates univ (Pi.evalMonoidHom F) (fun _ hg => funext fun i => hg i (mem_univ i))

def permAction (G : Type u) [Group G] : G →* Perm (Coordinate (socle G)) :=
  (permute _).comp (onSocle G)

abbrev stabilizer (G : Type u) [Group G] := (permAction G).ker

theorem socle_le : socle G ≤ stabilizer G := by
  intro x hx
  let s : socle G := ⟨x,hx⟩
  change permute (socle G) (MulAut.conjNormal s.val) = 1
  rw [MulAut.conjNormal_val,inner_fixed]

theorem stable (x : stabilizer G) (i : Coordinate (socle G)) :
    i.K.map (onSocle G x.val).toMonoidHom = i.K := by
  have eq : pull (onSocle G x.val)⁻¹ i = i :=
    DFunLike.congr_fun (MonoidHom.mem_ker.mp x.property) i
  ext a
  rw [Subgroup.mem_map_equiv]
  exact (mem_pull (onSocle G x.val)⁻¹ i a).symm.trans (by rw [eq])

def actFactor (i : Coordinate (socle G)) : stabilizer G →* MulAut i.Factor where
  toFun x := QuotientGroup.congr i.K i.K (onSocle G x.val) (stable x i)
  map_one' := by
    apply MulEquiv.ext
    intro t
    obtain ⟨s,rfl⟩ := i.onto t
    rw [proj,QuotientGroup.mk'_apply,QuotientGroup.congr_mk,Subgroup.coe_one,map_one]
    rfl
  map_mul' x y := by
    apply MulEquiv.ext
    intro t
    obtain ⟨s,rfl⟩ := i.onto t
    rw [MulAut.mul_apply,proj,QuotientGroup.mk'_apply,QuotientGroup.congr_mk,
      QuotientGroup.congr_mk,QuotientGroup.congr_mk,Subgroup.coe_mul,map_mul,MulAut.mul_apply]

theorem act_proj (i : Coordinate (socle G)) (x : stabilizer G) (s : socle G) :
    actFactor i x (i.proj s) = i.proj (onSocle G x.val s) :=
  QuotientGroup.congr_mk i.K i.K (onSocle G x.val) (stable x i) s

def toOuter (G : Type u) [Group G] : stabilizer G →*
    (∀ i : Coordinate (socle G), Out i.Factor) where
  toFun x i := QuotientGroup.mk' (inners i.Factor) (actFactor i x)
  map_one' := funext fun i => by rw [map_one,map_one]; rfl
  map_mul' x y := funext fun i => by rw [map_mul,map_mul]; rfl

theorem outer_kernel (x : stabilizer G) : x ∈ (toOuter G).ker ↔
    ∀ i : Coordinate (socle G), ∃ a : i.Factor, MulAut.conj a = actFactor i x := by
  have mem (i : Coordinate (socle G)) :
      toOuter G x i = 1 ↔ actFactor i x ∈ inners i.Factor := by
    change QuotientGroup.mk' _ _ = 1 ↔ _
    rw [← MonoidHom.mem_ker,QuotientGroup.ker_mk']
  exact ⟨fun h i => (mem i).mp (congrFun (MonoidHom.mem_ker.mp h) i),
    fun h => MonoidHom.mem_ker.mpr (funext fun i => (mem i).mpr (h i))⟩

end QIso.Factors
