import Quasigroup.BlockEquation
import Quasigroup.CountedSplit

/-! A recursive call carries the generating list and the membership
procedure for the actual subgroup. Its answer can be returned as a short list. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Mixed
open Short Schreier Glue Gluing Gluing.Calls Tensor
universe u v w r
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    [DistribMulAction G M] {I : Type r} [MulAction G I]

structure Input (G : Type u) [Group G] where
  gens : List G
  all : groupOf gens = ⊤
  member : G → List G → Bool
  test : ∀ g S, member g S = true ↔ g ∈ groupOf S

def Input.sub (x : Input G) (H : Subgroup G) (T : List H)
    (all : groupOf T = ⊤) : Input H :=
  ⟨T,all,fun g L => x.member g.val (L.map H.subtype), Sims.member_subtype x.test H⟩

def Input.localize (x : Input G) (S : List G) : Input (groupOf S) :=
  x.sub _ _ (internal_all S)

variable [Finite G] {A : G → Prop} {b : ℕ}

def listReply (r : Reply G) (sound : r.Correct A) :
    {s : State G // (reply s).Correct A ∧ compressed s} := by
  cases r with
  | no => exact ⟨none,sound,trivial⟩
  | yes u S =>
    let q := Short.subset S
    refine ⟨some (u,q.choose),fun g => (sound g).trans ?_,?_⟩
    · change g ∈ coset u (Subgroup.closure S) ↔ g ∈ coset u (groupOf q.choose)
      rw [q.choose_spec.2.1]
    exact q.choose_spec.2.2.trans (Subgroup.card_le_card_group _)

structure Charged (A : G → Prop) (b : ℕ) where
  answer : Reply G
  sound : answer.Correct A
  charge : ℕ
  limit : charge ≤ b

def charged {P : Patch G M} {w : M} (x : P.Counted w b)
    (iff : ∀ g, A g ↔ P.error g = w) : Charged A b :=
  ⟨x.reply.val,fun g => (iff g).trans (x.reply.property g),x.calls,x.within⟩

def Charged.output (x : Charged A b) := listReply x.answer x.sound

def unshift {S : List G} {u : G}
    (x : Charged (fun g : groupOf S => A (u*g.val)) b) :
    {s : State G // (reply s).Correct (fun g => g ∈ coset u (groupOf S) ∧ A g)} := by
  refine ⟨restore u S x.output.val,fun g => ?_⟩
  rw [restore_iff]
  constructor
  · rintro ⟨h,m⟩
    let t : groupOf S := ⟨u⁻¹*g,h⟩
    have e : u*t.val = g := mul_inv_cancel_left _ _
    exact ⟨t,(x.output.property.1 t).mp (show A (u*t.val) by rw [e]; exact m),e⟩
  rintro ⟨t,h,rfl⟩
  exact ⟨mem_coset.mpr ⟨t.val,t.property,rfl⟩,(x.output.property.1 t).mpr h⟩

end QIso.Mixed
