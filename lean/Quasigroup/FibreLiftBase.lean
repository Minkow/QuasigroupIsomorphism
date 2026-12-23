import Quasigroup.FibreLiftKernel

/-! For the common base projection, any lift of an allowed parameter works. Adjoin every single-coordinate shift, with no enumeration of the full kernel. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLift
open Short Glue Schreier
universe u v w t r
variable {H : Type u} [Group H] {G : Type v} [Group G] {π : H →* G} {P : Set H}
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 15200
open Active BatchSlice Finset
variable {I : Type w} [Fintype I] {K : I → Type t} [∀ i, Group (K i)]
    {J : Type r} {strip : J → Finset I}
    {D : Extension K π} {B : Extension.Tests π J} {A : System K strip}
variable [∀ i, Finite (K i)] (s : Section π)

theorem allowed (B : Extension.Tests π J) (y : G) (p : y ∈ π '' B.projected) :
    seed s y p ∈ B.projected := by
  have f := seed_ok s y p
  obtain ⟨x,h,e⟩ := p
  exact (B.projected_base (f.trans e.symm)).mpr h

def base (D : Extension K π) (B : Extension.Tests π J) : Data π B.projected where
  closed := B.closed
  recover := seed s
  correct y p := ⟨allowed s B y p,seed_ok s y p⟩
  extra _ _ := singles D (fun i => list (K i))
  kernel a ha := kernel_iff D _ (fun _ => ⊤)
    (fun _ _ => iff_of_true (present _) (Subgroup.mem_top _)) a (fun x =>
      iff_of_true ((B.projected_base (by rw [map_mul,D.projected,mul_one])).mpr ha)
        (fun _ => Subgroup.mem_top _))

theorem base_length (D : Extension K π) (B : Extension.Tests π J)
    {M : ℕ} (cap : ∀ i, Nat.card (K i) ≤ M) (a : H) (h : a ∈ B.projected) :
    ((base s D B).extra a h).length ≤ Nat.card I * M :=
  length D _ fun i => (BatchSlice.size (K i)).trans_le (cap i)

end QIso.FibreLift

