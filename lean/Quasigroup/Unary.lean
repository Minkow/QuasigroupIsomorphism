import Quasigroup.GroupRows

/-! Intersect all one-slot projections before taking a characteristic
layer. This preserves every solution and strictly reduces the active
order whenever a projection is deficient. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active
open Subgroup
universe u v w a b
variable {I : Type u} {K : I → Type v} {M : I → Type w}
    [∀ i, Group (K i)] [∀ i, Group (M i)]
    {L : Subgroup (∀ i, K i)} {o : I}

namespace System
variable {J : Type a} {strip : J → Finset I} (A : System K strip)

def unary (i : I) : Subgroup (K i) :=
  ⨅ j, ⨅ h : i ∈ strip j, (project (A.rows j) ⟨i,h⟩).range

theorem unary_iff (i : I) (x : K i) :
    x ∈ A.unary i ↔ ∀ j (h : i ∈ strip j), ∃ y ∈ A.rows j, y ⟨i,h⟩ = x := by
  simp only [unary,Subgroup.mem_iInf,MonoidHom.mem_range]
  exact forall_congr' fun _ => forall_congr' fun _ =>
    ⟨fun ⟨y,e⟩ => ⟨_,y.property,e⟩,fun ⟨y,hy,e⟩ => ⟨⟨y,hy⟩,e⟩⟩

theorem unary_exact : A.Full ↔ ∀ i, A.unary i = ⊤ := by
  constructor
  · intro full i
    apply top_unique
    intro x _
    rw [A.unary_iff]
    intro j h
    obtain ⟨a,t⟩ := full j ⟨i,h⟩ x
    exact ⟨_,a.property,t⟩
  intro all j i x
  obtain ⟨y,hy,eq⟩ := (A.unary_iff i.val x).mp (by rw [all]; trivial) j i.property
  exact ⟨⟨y,hy⟩,eq⟩

def emb (i : I) := (A.unary i).subtype

abbrev cut := A.region A.emb

theorem emb_injective : Function.Injective (product A.emb) :=
  fun _ _ e => funext fun i => Subtype.ext (congrFun e i)

theorem covers {x : ∀ i, K i} (ok : A.solution x) : ∃ y, product A.emb y = x := by
  have allow (i : I) : x i ∈ A.unary i := (A.unary_iff _ _).mpr fun j h =>
    ⟨_,ok j,rfl⟩
  exact ⟨fun i => ⟨x i,allow i⟩,rfl⟩

theorem cut_exact : A.cut.kernel.map (product A.emb) = A.kernel := by
  ext x
  rw [A.member,Subgroup.mem_map]
  constructor
  · rintro ⟨y,h,rfl⟩
    exact (A.cut.member y).mp h
  intro h
  obtain ⟨y,rfl⟩ := A.covers h
  exact ⟨y,(A.cut.member _).mpr h,rfl⟩

theorem proper (h : ¬A.Full) : ¬Function.Surjective (product A.emb) := by
  intro onto
  apply h
  rw [A.unary_exact]
  intro i
  apply top_unique
  intro x _
  obtain ⟨y,e⟩ := onto (Pi.mulSingle i x)
  have t : (y i).val = x := (congrFun e i).trans (Pi.mulSingle_eq_same _ _)
  exact t ▸ (y i).property

theorem decrease [Finite I] [∀ i, Finite (K i)] (h : ¬A.Full) :
    Nat.card (∀ i, ↥(A.unary i)) < Nat.card (∀ i, K i) := by
  letI := Fintype.ofFinite (∀ i, ↥(A.unary i))
  letI := Fintype.ofFinite (∀ i, K i)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_not_surjective _ A.emb_injective (A.proper h)

end System
end QIso.Glue.Active
