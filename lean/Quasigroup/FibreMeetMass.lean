import Quasigroup.FibreMeetCover

/-! Both the whole joint group and its matrix kernel embed in the corresponding products. Use extension subadditivity on the kernel and logarithmic order only on the whole group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreMeet
open Short Schreier Glue Equiv Carry AxisLift Factors
universe u
variable {G : Type u} [Group G] {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 19500
set_option synthInstance.maxHeartbeats 350000

variable {l m : List Axis.{u}}
variable (E : Cover G (space l).T)

def kernel : (square E).matrices.ker →* E.matrices.ker × E.matrices.ker := by
  let K := (square E).matrices.ker
  have eq (x : K) : splitT l l x.val.val.2 = 1 := by
    rw [show x.val.val.2 = 1 from x.property,map_one]
  exact (((left E).comp K.subtype).codRestrict _ fun x =>
    show E.matrices (left E x.val) = 1 from congrArg Prod.fst (eq x)).prod
      (((right E).comp K.subtype).codRestrict _ fun x =>
        show E.matrices (right E x.val) = 1 from congrArg Prod.snd (eq x))

theorem kern_inj : Function.Injective (kernel E) := by
  intro x y e
  apply Subtype.ext
  apply separate E
  exact Prod.ext (congrArg (fun z : E.matrices.ker × E.matrices.ker => z.1.val) e)
    (congrArg (fun z : E.matrices.ker × E.matrices.ker => z.2.val) e)

variable [Finite G]
theorem square_order : bits (square E).joint ≤ 2 * bits E.joint := by
  rw [two_mul,←prod_bits]
  exact Factors.bits_mono _ (separate E)

theorem product_mass (G : Type u) [Group G] [Finite G] : xi (G × G) ≤ 2 * xi G := by
  let f := MonoidHom.snd G G
  let v := (MonoidHom.fst G G).comp f.ker.subtype
  have j : Function.Injective v := fun x y e =>
    Subtype.ext (Prod.ext e (show x.val.2 = y.val.2 from
      (show x.val.2 = 1 from x.property).trans (show y.val.2 = 1 from y.property).symm))
  rw [two_mul]
  exact (xi_le_extension f).trans (add_le_add (xi_injective v j) le_rfl)

theorem square_mass : xi (square E).matrices.ker ≤ 2 * xi E.matrices.ker :=
  (xi_injective _ (kern_inj E)).trans (product_mass _)

end QIso.FibreMeet

