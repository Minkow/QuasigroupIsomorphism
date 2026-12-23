import Quasigroup.AxisPlacePiece

/-! For a foreign characteristic restrict to the inverse image of the first row. No normal generation assertion in the full stabilizer is needed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.AxisPlace
open Matrix AxisFrame AxisHold AxisScreen Cross
universe u v w
variable {G W : Type u} [Group G] [Group W] {l q p d a r b : ℕ}
    [Fact l.Prime] {t : Fin 3 → W}
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 17000
set_option synthInstance.maxHeartbeats 200000

variable (π : G →* W) (H : Subgroup W)

def fibre : H.comap π →* H :=
  (π.comp (H.comap π).subtype).codRestrict H (fun g => g.property)

theorem fibre_sur (sur : Function.Surjective π) : Function.Surjective (fibre π H) := by
  intro w
  obtain ⟨g,e⟩ := sur w.val
  exact ⟨⟨g,show π g ∈ H from e ▸ w.property⟩,Subtype.ext e⟩

omit [Fact l.Prime] in
theorem fibre_ker (pg : IsPGroup l π.ker) : IsPGroup l (fibre π H).ker := by
  intro x
  have xk : x.val.val ∈ π.ker := congrArg Subtype.val (MonoidHom.mem_ker.mp x.property)
  obtain ⟨n,h⟩ := pg ⟨x.val.val,xk⟩
  exact ⟨n,Subtype.ext (Subtype.ext (congrArg (fun y : π.ker => y.val) h))⟩

theorem other [Fact p.Prime] (size : Room d a r) (F : Six l r →* W)
    (each : ∀ i, Piece F q (t i)) (cop : q.Coprime l) (ne : p ≠ l) :
    Fits t l q p d a r := by
  refine ⟨thin size cop (fun i => ⟨F,each i⟩),?_⟩
  intro Y _ _ f sur pg x common pos
  have mem : f (x 0) ∈ F.range := by rw [pos]; exact (each 0).mem
  let z : F.range.comap f := ⟨x 0,mem⟩
  intro A _ _ k order cap ρ
  exact Screen.other (G := Y) (p := p) (b := a) (H := F.range.comap f) (W := F.range) (l := l) (q := q)
    (J := Index r) (K := ZMod l) (s := x) (F.range.comap f).subtype (fibre f F.range) (fibre_sur f _ sur)
    (fibre_ker f _ pg) F.rangeRestrict (full_normal F.rangeRestrict_surjective) ne
    (by rw [count]; have := size.copies; omega)
    (by rw [count]; exact size.gap) z cop.symm (Subtype.ext (common.exp 0)) rfl order cap ρ

end QIso.AxisPlace

