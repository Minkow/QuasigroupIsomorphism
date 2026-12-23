import Quasigroup.OffsetRows

/-! Exact coarse and fine problems. In the first step each row can
choose its own kernel correction. Only the fine problem requires one
common correction on each slot. -/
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

def send (π : ∀ i, K i →* M i) (b : Offsets K strip) : Offsets M strip :=
  fun j => onRow π (strip j) (b j)

def pull (π : ∀ i, M i →* K i) (b : Offsets K strip) (x : ∀ i, K i)
    (z : Offsets M strip) :=
  ∀ j, read K (strip j) x * onRow π (strip j) (z j) ∈ coset (b j) (A.rows j)

variable {A} {b : Offsets K strip} {x : ∀ i, K i}

theorem pull_iff {π : ∀ i, M i →* K i} {z : Offsets M strip} (pick : A.pull π b x z)
    (y : ∀ i, M i) :
    (A.region π).accepts z y ↔ A.accepts b (x * product π y) := by
  apply forall_congr'
  intro j
  rw [difference (pick j),map_mul,mul_inv_rev,mul_assoc,inv_mul_cancel_left]
  change onRow π (strip j) _ ∈ A.rows j ↔ _
  rw [map_mul,map_inv]
  rfl

variable (π : ∀ i, K i →* M i)

abbrev fibers (π : ∀ i, K i →* M i) (i : I) := (π i).ker.subtype

theorem coset_image {G : Type*} {H : Type*} [Group G] [Group H]
    (f : G →* H) (A : Subgroup G) (b y : G) :
    f y ∈ coset (f b) (A.map f) ↔ ∃ x ∈ coset b A, f x = f y := by
  rw [mem_coset]
  constructor
  · rintro ⟨_,⟨t,h,rfl⟩,e⟩
    exact ⟨b*t,mem_coset.mpr ⟨t,h,rfl⟩,(map_mul f _ _).trans e⟩
  rintro ⟨x,h,e⟩
  rw [← e]
  obtain ⟨t,u,rfl⟩ := mem_coset.mp h
  exact ⟨_,Subgroup.mem_map_of_mem _ u,(map_mul f _ _).symm⟩

theorem same {y : ∀ i, K i} : product π y = product π x ↔
    ∃ z, y = x * product (fibers π) z := by
  constructor
  · intro eq
    have a (i) : (x i)⁻¹ * y i ∈ (π i).ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,show π i (y i) = _ from congrFun eq i]
      exact inv_mul_cancel _
    exact ⟨fun i => ⟨_,a i⟩,funext fun _ => (mul_inv_cancel_left _ _).symm⟩
  rintro ⟨z,rfl⟩
  funext i
  change π i (x i * (z i).val) = _
  rw [map_mul,MonoidHom.mem_ker.mp (z i).property,mul_one]
  rfl

theorem coarse_iff :
    (A.coarse π).accepts (send π b) (product π x) ↔ ∃ z, A.pull (fibers π) b x z := by
  have slot (j) :
      read M (strip j) (product π x) ∈ coset (send π b j) ((A.coarse π).rows j) ↔
      ∃ z : Tuple (fun i => ↥(π i).ker) (strip j),
        read K (strip j) x * onRow (fibers π) (strip j) z ∈ coset (b j) (A.rows j) := by
    rw [show read M (strip j) (product π x) = onRow π (strip j) (read K (strip j) x) from rfl,
      send,coarse,coset_image]
    constructor
    · rintro ⟨y,h,e⟩
      obtain ⟨z,rfl⟩ := (same (fun i : ↥(strip j) => π i.val)).mp e
      exact ⟨z,h⟩
    rintro ⟨z,h⟩
    exact ⟨_,h,(same (fun i : ↥(strip j) => π i.val)).mpr ⟨z,rfl⟩⟩
  constructor
  · intro h
    choose z hz using fun j => (slot j).mp (h j)
    exact ⟨z,hz⟩
  rintro ⟨z,h⟩ j
  exact (slot j).mpr ⟨z j,h j⟩

theorem fiber_exact {z : Offsets (fun i => ↥(π i).ker) strip}
    (pick : A.pull (fibers π) b x z) {y : ∀ i, K i} :
    (A.accepts b y ∧ product π y = product π x) ↔
      ∃ t, (A.region (fibers π)).accepts z t ∧ x * product (fibers π) t = y := by
  rw [same]
  constructor
  · rintro ⟨h,t,rfl⟩
    exact ⟨t,(pull_iff pick t).mpr h,rfl⟩
  rintro ⟨t,h,rfl⟩
  exact ⟨(pull_iff pick t).mp h,t,rfl⟩

end System
end QIso.Glue.Active
