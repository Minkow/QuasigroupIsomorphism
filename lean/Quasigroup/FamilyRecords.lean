import Quasigroup.RecordIdentity
import Quasigroup.RecordTheorem

/-! Work directly with lists of records on the two sides. Their
preimages in the lists are existential because the objects to be
transported are sets of classes. -/
set_option autoImplicit false
namespace QIso.Records
open Short Schreier Glue
universe u v w
variable {G : Type u} [Group G]
namespace Relation
variable {R : Type v} (A : Relation G R) (solveOne : G → List G → R → R → State G)

variable (U V : List R)

def family (g : G) :=
  (∀ x ∈ U, ∃ y ∈ V, A.allows x y g) ∧ (∀ y ∈ V, ∃ x ∈ U, A.allows x y g)

def names := U.map (A.tag 1)

theorem family_iff [DecidableEq A.Class] (g : G) :
    Maps (A.names U).toFinset (A.names V).toFinset g ↔ A.family U V g := by
  simp only [Maps,List.mem_toFinset,names,List.mem_map]
  constructor
  · intro t
    constructor
    · intro x hx
      obtain ⟨y,m,e⟩ := (t _).mp ⟨x,hx,rfl⟩
      exact ⟨y,m,(A.original _ _ _).mp e.symm⟩
    intro y hy
    obtain ⟨x,m,e⟩ := (t (g⁻¹ • A.tag 1 y)).mpr ⟨y,hy,(smul_inv_smul _ _).symm⟩
    exact ⟨x,m,(A.original _ _ _).mp (by rw [e,smul_inv_smul])⟩
  rintro ⟨s,t⟩ z
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨y,hy,e⟩ := s x hx
    exact ⟨y,hy,((A.original _ _ _).mpr e).symm⟩
  rintro ⟨y,m,h⟩
  obtain ⟨x,hx,e⟩ := t y m
  exact ⟨x,hx,MulAction.injective g (((A.original _ _ _).mpr e).trans h)⟩

theorem transport [Finite G] (r : G) (S : List G)
    {a b k d z : ℕ} (hz : 0 < z) (bound : 100*(a+1)*(b+1)*z ≤ k)
    (large : 2*(b+1)*z ≤ d) (order : Nat.card (groupOf S) ≤ 2^(a*d*d))
    (left : U.length ≤ 2^(b*d)) (right : V.length ≤ 2^(b*d))
    (ok : A.Correct solveOne)
    (colors : List G → List A.Class → (A.Class → Bool) → (A.Class → Bool) → State G)
    (valid : ∀ S (D : List A.Class), Stable S D → D.length ≤ 2^((b+k)*d) →
      ∀ c d, (reply (colors S D c d)).Correct (Color S D c d)) :
    letI := A.decideEq solveOne ok
    let T := A.onClasses solveOne colors
    let F := solve T (A.names U) (A.names V) (2^(k*d)) r S (a*d/k)
    (reply F.answer).Correct (fun g => g ∈ coset r (groupOf S) ∧ A.family U V g) ∧
    F.nodes + F.comparisons ≤ 2^(d*d/z) ∧ F.leaves ≤ 2^(d*d/(100*z)) := by
  letI := A.decideEq solveOne ok
  have t := reduction (A.onClasses solveOne colors) (A.names U) (A.names V) r S
    hz bound large order (by simpa [names] using left) (by simpa [names] using right) (A.translated solveOne ok _ colors valid)
  exact ⟨fun g => (and_congr_right (fun _ => (A.family_iff U V g).symm)).trans (t.1 g),t.2⟩

end Relation
end QIso.Records
