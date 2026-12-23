import Quasigroup.FibrePinFilter
import Quasigroup.FibrePinPrice

/-! One unary comparison first transports a region. On a positive answer, solve the entire row family in the corresponding joint image. The cost includes either outcome of the gate. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibrePin
open Glue Glue.Active FibreAction FibreLink Equiv Short Schreier Finset
universe u
variable {I G H : Type u} [Group G] [Group H] {K : I → Type u} [∀ i, Group (K i)]
    {π : H →* G} (D : Extension K π) (B : Board H)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 350000
open Family FibreArchive FibrePass FibreRead FibreScale FibreMeter KnownBoard PrimeCuts Clifford
variable {α β δ O T : Type u} [Fintype α] [Group O] [Finite O] {P : Table α} {V : Family P}
    {n k c m : ℕ} {ε : ℝ} {C F : Call V 3 (fun _ => (k:ℝ)*m) O} {i j : V.Names}
    {Q : Table β} {w : Follow.Ink δ} {u : α → δ} {v : β → δ} {e : α ≃ β}
    (U : Origin F Q w u v e n k) (p : Provider O n k c ε) (size : Fintype.card α ≤ n)
    (room : m ≤ costLog n) (t : Input C T n k) (A : Frame C (maximum n k))
    (q : FibreArchive.Path F C n k)
variable (g : C.proj.range) (L : List C.proj.range) (x y : V.Names)

def entry :
    {z : (rate n c ε).Shot C.proj.range //
      (reply z.state).Correct (fun h => h ∈ coset g (groupOf L) ∧
        (seen (C := C) .unary).edge x y h)} := by
  let r := gate p size room t A g L x y
  cases v : r.state with
  | none =>
    refine ⟨⟨none,r.spent,r.paid.trans ?_⟩,Reply.rejected.mpr ?_⟩
    · exact (le_add_of_nonneg_right (FibreMeter.nonneg _ _)).trans (combined p.w (2*k))
    rintro ⟨z,h,m⟩
    have e := (r.correct z).mp ⟨h,((edge t A x y z).mp m).1⟩
    rw [v] at e
    exact e
  | some z =>
    obtain ⟨b,S⟩ := z
    have h : ∀ y', y' ∈ coset b (groupOf S) ↔ y' ∈ coset g (groupOf L) ∧
        perm t A y' (position A x) = position A y := by
      intro a
      have f := r.correct a
      rw [v] at f
      exact f.symm
    let s := cut t A x y b S (fun a e => ((h a).mp e).2)
    let z := s.solve U p size room t A q
    refine ⟨⟨z.state,r.spent + z.spent,?_⟩,?_⟩
    · rw [Nat.cast_add]
      exact (add_le_add r.paid z.paid).trans (combined p.w _)
    intro a
    refine Iff.trans ?_ (z.correct a)
    dsimp only
    rw [edge t A x y a,Cut.target,show s.front = b from front t A x y b S
      (fun a e => ((h a).mp e).2),show s.keys = S from rfl,h]
    exact and_assoc.symm

end QIso.FibrePin

