import Quasigroup.FibreNodeGlue

/-! The endpoint marks are fixed across three comparisons. At a shared middle position only the target position has to match. We keep both endpoint lifts explicit until the two comparisons are composed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreNode
open Consistency Glue Glue.Active Equiv
universe u
variable {I G H J X : Type u} [Group G] [Group H] {T : I → Type u} [∀ i, Group (T i)]
    {π : H →* G} {D : Extension T π} (B : Extension.Tests π J)
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 17000
variable [Fintype I] [∀ i, IsSimpleGroup (T i)] {na : ∀ i, Diagonal.Nonabelian (T i)}
namespace Route
variable (M : Route D na X)
variable {n : ℕ} {i j k l : I} {x y z : X} {g h r : G}

theorem rep : M.Cell B n i j x y g ↔
    ∃ a b, M.tag i a = x ∧ M.tag j b = y ∧ Link D B n i j a b g := by
  exact ⟨fun ⟨a,b,u,v,w⟩ => ⟨a,b,u.2,v.2,u.1,v.1,w⟩,
    fun ⟨a,b,p,q,s,t,w⟩ => ⟨a,b,⟨s,p⟩,⟨t,q⟩,w⟩⟩

theorem aligned {a b : H} (p : M.tag k b = x) (q : M.tag i a = x) :
    D.move na b k = D.move na a i := by rw [←M.land,←M.land,p,q]

theorem compose {a b c : H} (p : M.tag i a = x) (q : M.tag k b = x) (w : M.tag k c = y) :
    M.tag i (c*b⁻¹*a) = y := (M.merge (q.trans p.symm)).trans w

theorem closed (s : M.Cell B n i j x y g) (t : M.Cell B n i j x y h)
    (u : M.Cell B n i j x y r) : M.Cell B n i j x y (r*h⁻¹*g) := by
  obtain ⟨a,b,p,q,v⟩ := (M.rep B).mp s
  obtain ⟨c,d,e,f,w⟩ := (M.rep B).mp t
  obtain ⟨l,o,j₁,j₂,z⟩ := (M.rep B).mp u
  exact (M.rep B).mpr ⟨_,_,M.compose p e j₁,M.compose q f j₂,
    join B na (M.aligned e p) (M.aligned f q) v w z⟩

def Via (n : ℕ) (i j : I) (x y : X) (k l : I) (g : G) :=
  ∃ z, M.owner z = l ∧ M.Cell B n i k x z g ∧ M.Cell B n k j z y g

theorem paired : M.Via B n i j x y k l g ↔
    ∃ a b c, M.tag i a = x ∧ M.tag j b = y ∧ D.move na c k = l ∧
      Link D B n i k a c g ∧ Link D B n k j c b g := by
  constructor
  · rintro ⟨z,eq,s,t⟩
    obtain ⟨a,c,p,q,v⟩ := (M.rep B).mp s
    obtain ⟨c',b,_,w,u⟩ := (M.rep B).mp t
    have uc : M.At k z g c := ⟨v.2.1,q⟩
    have ub : M.At j y g b := ⟨u.2.1,w⟩
    refine ⟨a,b,c,p,w,by rw [←M.land,q,eq],v,uc.1,ub.1,?_⟩
    exact M.change_lifts B uc.1 uc ub t
  · rintro ⟨a,b,c,p,q,r,s,t⟩
    exact ⟨_,(M.land k c).trans r,(M.rep B).mpr ⟨a,c,p,rfl,s⟩,
      (M.rep B).mpr ⟨c,b,rfl,q,t⟩⟩
end Route

end QIso.FibreNode

