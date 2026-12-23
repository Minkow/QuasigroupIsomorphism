import Quasigroup.GroupReply
import Mathlib.Data.Set.Card

/-! Size of a generating set carried in a finite group reply. -/
noncomputable section
set_option autoImplicit false
namespace QIso

def Glue.Reply.number {G : Type*} : Reply G → ℕ
  | .no => 0
  | .yes _ s => s.ncard

end QIso
