import Quasigroup.FormScanGrow
import Quasigroup.CyclicFieldSimple

/-! In a cyclic module the propagated row recovers every invariant map additive in its first argument. The trial procedure need not know which candidate has these properties. -/
set_option autoImplicit false
namespace QIso.FormScan
open CyclicScan Short Module FlagScan Schreier
universe u v w
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    [DecidableEq V] (S : List G)
set_option maxHeartbeats 620000

def propagate (A : Deck V) (a : V) (f : V → V) : Table V :=
  iterate S A A.entries.length {0,a} (fun z => if z = a then f else 0)

variable {B : Table V} (fix : ∀ (g : G) x y, B (g • x) (g • y) = B x y)
    (diff : ∀ x z y, B (x-z) y = B x y - B z y)

include fix diff
theorem propagate_eq (gen : groupOf S = ⊤) (A : Deck V) (a : V) (span : Spans G a) :
    propagate S A a (B a) = B := by
  letI := A.present
  have h (x : V) : x ∈ cyclic S a :=
    span (CyclicField.primary S a) (fun g => (closed S a).act g (by rw [gen]; trivial))
      (CyclicScan.self S a) x
  have z : B 0 = 0 := by
    funext y
    simpa only [sub_self,Pi.zero_apply] using diff 0 0 y
  rw [propagate,A.size]
  funext x
  apply grow_eq S fix diff A _ _ _ _ x (h x)
  intro y u
  split
  · exact congrArg B (by symm; assumption)
  rename_i m
  have p := (Finset.mem_insert.mp u).resolve_right (by simpa using m)
  exact z.symm.trans (congrArg B p.symm)

end QIso.FormScan

