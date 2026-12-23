import Quasigroup.CircuitRoute

/-! A long shortest route produces k neighbourhoods with no edge
between different neighbourhoods. Short routes give the seed lines. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank
open Finset Function
universe u
variable {X : Type u} [DecidableEq X] {R : Rank X} {x y z a : X} {k m n : ℕ}

def Separated (R : Rank X) (k : ℕ) (f : Fin k → X) :=
  ∀ i j, i ≠ j → ∀ a b, R.Neighbor (2*k) (f i) a → R.Neighbor (2*k) (f j) b →
    a ≠ b ∧ ¬R.Edge (2*k) a b

def Crowded (R : Rank X) (k : ℕ) :=
  ∀ f : Fin k → X, (∀ i, ∃ a, R.Neighbor (2*k) (f i) a) → ¬R.Separated k f

theorem far_centers (shortest : ∀ n, R.Route (2*k) x y n → m ≤ n)
    {i j : ℕ} (order : i < j) (stop : 4*j ≤ m)
    {p q : X} (left : R.Route (2*k) x p (4*i)) (right : R.Route (2*k) q y (m-4*j))
    {a b : X} (ha : R.Neighbor (2*k) p a) (hb : R.Neighbor (2*k) q b) :
    a ≠ b ∧ ¬R.Edge (2*k) a b := by
  have e := left.append ha.1.route
  have f := hb.1.symm.route.append right
  constructor
  · rintro rfl
    have := shortest _ (e.append f)
    omega
  intro edge
  have := shortest _ ((e.append edge.route).append f)
  omega

theorem short_route (crowd : R.Crowded k) (first : ∃ a, R.Neighbor (2*k) x a)
    (con : R.Connected (2*k) x y) : ∃ n < 4*k, R.Route (2*k) x y n := by
  obtain ⟨m,p,shortest⟩ := con.shortest
  refine ⟨m,?_,p⟩
  by_contra! big
  have fit (i : Fin k) : 4*i.val ≤ m := by omega
  choose f l r using fun i => p.split (fit i)
  apply crowd f (fun i => (l i).spread first)
  intro i j ne a b ha hb
  rcases lt_or_gt_of_ne ne with f|f
  · exact far_centers shortest f (fit j) (l i) (r j) ha hb
  have e := far_centers shortest f (fit i) (l j) (r i) hb ha
  exact ⟨e.1.symm,fun h => e.2 h.symm⟩

variable [Fintype X]

def inclusion (S : Finset X) : ↥S ↪ X := Embedding.subtype _

theorem part_seed (crowd : R.Crowded k) (first : ∃ a, R.Neighbor (2*k) x a) :
    (R.pull (inclusion (R.part (2*k) x))).SeedLines (10*k^2) := by
  intro u v pair
  obtain ⟨m,p⟩ := mem_part.mp u.property
  have path := (show R.Connected (2*k) x u.val from ⟨m,p⟩).symm.trans (mem_part.mp v.property)
  obtain ⟨n,len,route⟩ := short_route crowd (p.spread first) path
  have ne : u.val ≠ v.val := fun e => pair.ne (Subtype.ext e)
  obtain ⟨C,sub,cc,uc,vc,ct⟩ := route.circuit ⟨_,p⟩ ne
  let T := C.subtype (fun a => a ∈ R.part (2*k) x)
  let i := inclusion (R.part (2*k) x)
  have eq : T.image i = C := by
    ext a
    constructor
    · intro ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      exact mem_subtype.mp hb
    exact fun h => mem_image.mpr ⟨⟨a,sub h⟩,mem_subtype.mpr h,rfl⟩
  have orig : R.Circuit (T.image i) := eq.symm ▸ cc
  apply (orig.pull i).seed pair (mem_subtype.mpr uc) (mem_subtype.mpr vc)
  rw [← card_image_of_injective T i.injective,eq]
  exact ct.trans ((Nat.mul_le_mul_right _ len.le).trans (by nlinarith))

end QIso.Geometry.Rank
