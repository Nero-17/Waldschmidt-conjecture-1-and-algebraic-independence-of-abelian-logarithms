import Mathlib
namespace Q484.Height
open Filter Topology

variable (p : ℕ) (X : Type*) [AddCommGroup X]

abbrev rankFineLevel (n : ℕ) : AddSubgroup X :=
  (p ^ n • AddMonoidHom.id X : X →+ X).range

def rankFineCore : AddSubgroup X := ⨅ n : ℕ, rankFineLevel p X n
abbrev rankFineLimit := X ⧸ rankFineCore p X

def rankFineLimitMap : X →+ rankFineLimit p X := QuotientAddGroup.mk' _
def rankFineLimitProjection (n : ℕ) : rankFineLimit p X →+ X ⧸ rankFineLevel p X n :=
  QuotientAddGroup.map _ _ (AddMonoidHom.id X) (iInf_le (rankFineLevel p X) n)

theorem rankFineLimitSurjective : Function.Surjective (rankFineLimitMap p X) :=
  QuotientAddGroup.mk'_surjective _

theorem rankFineLimitProj :
    ∀ n : ℕ, ∃ r : rankFineLimit p X →+ X ⧸ (p^n • AddMonoidHom.id X : X →+ X).range,
      ∀ x, r (rankFineLimitMap p X x) = QuotientAddGroup.mk x :=
  fun n => ⟨rankFineLimitProjection p X n, fun _ => rfl⟩

variable [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X]

theorem rankFineLimitContinuous : Continuous (rankFineLimitMap p X) :=
  continuous_quot_mk

instance rankFineCoreClosed : IsClosed ((rankFineCore p X : AddSubgroup X) : Set X) := by
  change IsClosed (↑(⨅ n, rankFineLevel p X n) : Set X)
  rw [AddSubgroup.coe_iInf]
  apply isClosed_iInter
  intro n
  exact (isCompact_range (continuous_const_smul (p^n : ℕ) : Continuous (fun x : X => p^n • x))).isClosed

example : T2Space (rankFineLimit p X) := inferInstance
#check AddCommGroup.zmodModule
#check AddCommGroup.zmodModuleOfChar
#check IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
#check IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
#check ZMod.smul_def
#check QuotientAddGroup.t2Space
end Q484.Height
