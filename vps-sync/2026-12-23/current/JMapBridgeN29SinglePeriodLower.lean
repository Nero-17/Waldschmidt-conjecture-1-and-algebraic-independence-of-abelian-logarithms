import Q484.Katz.Entry76Plain
import Q484.JointCrystal.Entry75OrdinaryDegree
import Q484.JointCrystal.CMReferenceAFHodge
import Q484.Crystal.DefectField

namespace Q484.PackSeven
open Q484.Crystal Q484.Katz Q484.JointCrystal
variable (k : Type) {K α ι : Type} [Field k] [CharZero k] [Field K] [CharZero K]
    [Algebra k K]
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

/- N29pre → N30bound 条件支援。原卡所列 work/closure/pack1431/N30.txt 未找到，
   本稿按冻结卡声明绑定缺件，待原件到位后在 N30bound 单点下界调用处重验。
   M、i、j 要用同一实际提升的算子族、点和指定算子替换。
   t、d、plain 要由 N26 对该矩阵的迹、行列式及原理想等式提供。 -/
theorem n29SinglePeriodLower (M : α → ι → M₂) (i : α) (j : ι) (t d : k)
    (plain : entry75PlainStatement k (M i j) t d) :
    2 ≤ Algebra.trdeg k (periodField k (endoEntries M) {i}) ∧
    ¬ (∀ a b, M i j a b ∈ Set.range (algebraMap k K)) := by
  obtain ⟨orb,ht,hd⟩ := entry76_plain plain
  let D := IntermediateField.adjoin k
    (Set.range (fun ab : Fin 2 × Fin 2 => M i j ab.1 ab.2))
  have deg : Algebra.trdeg k D = 2 := katz_matrix_degree orb t d ht.symm hd.symm
  have incl : D ≤ periodField k (endoEntries M) {i} := by
    rw [cmReferenceAFSingleton,cmOperatorField]
    unfold D
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨ab,rfl⟩
    exact IntermediateField.subset_adjoin k _ ⟨(j,ab),rfl⟩
  refine ⟨deg.ge.trans (trdeg_monotone k incl),?_⟩
  intro all
  have bot : D = ⊥ := by
    apply eq_bot_iff.mpr
    unfold D
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨ab,rfl⟩
    change M i j ab.1 ab.2 ∈ Set.range (algebraMap k K)
    exact all ab.1 ab.2
  have hz : Algebra.trdeg k (⊥ : IntermediateField k K) = 0 :=
    trdeg_eq_zero (R := k) (A := ↥(⊥ : IntermediateField k K))
  rw [bot,hz] at deg
  exact (by norm_num : (0 : Cardinal) ≠ 2) deg

/- N30bound 精确次数调用位：下界由上一定理给出。B、hd 待替换为实际可逆
   Betti 比较矩阵及行列式非零证明。A、ha、he 待替换为同一族的基域作用、
   各项落在基域的证明和交织等式。line 待由该提升的 Hodge 线提供。 -/
theorem n29SinglePeriodTwo (M : α → ι → M₂) (i : α) (j : ι) (t d : k)
    (plain : entry75PlainStatement k (M i j) t d)
    (B : M₂) (hd : B.det ≠ 0) (A : ι → M₂)
    (ha : ∀ u a b, A u a b ∈ Set.range (algebraMap k K))
    (he : ∀ u, B * M i u = A u * B) (line : cmHodgeLine k B) :
    Algebra.trdeg k (periodField k (endoEntries M) {i}) = 2 :=
  cmReferenceAFHodgeTwo k M i B hd A ha he
    (n29SinglePeriodLower k M i j t d plain).1 line

#print axioms n29SinglePeriodLower
#print axioms n29SinglePeriodTwo
end Q484.PackSeven
