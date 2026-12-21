import Q484.HeightFull.ActualBostTransferDescend

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry

variable {K : Type} [Field K] [CharZero K] {A : AbelianVariety K}
  (E : VectorExtension A) (L : Type) [Field L] [Algebra K L]
  [IsAlgClosed L] [Algebra.IsAlgebraic K L]

/-- A section of the underlying torsor over the geometric base. No
compatibility with addition is required. -/
def actualBostSection : Prop :=
  ∃ s : actualArrowTest L A.variety ⟶ E.total,
    s ≫ E.projection = actualArrowFirst L A.variety

/-- The one-source specialization of Bost (5.8) in bases of the two lines.
The coordinate of a homomorphism on the kernel is the image of 1.
The equivalence includes rigidity for fixed maps on both ends. -/
def actualBostLineComparison : Prop :=
  E.degree = 1 ∧ ∃ c : L, (c = 0 → actualBostSection E L) ∧
    ∀ F : VectorExtension A, ∃ w : Fin F.degree → L,
      Nonempty (ActualArrowOver E F L ≃ {a : Fin F.degree → L // c • a = w})

theorem actualBostTransferNonSplit (compare : actualBostLineComparison E L)
    (ns : ¬ actualBostSection E L) : E.universal ∧ E.degree = 1 := by
  obtain ⟨hd,c,zero,classes⟩ := compare
  have hc : c ≠ 0 := fun h => ns (zero h)
  refine ⟨actualBostTransferDescend L E ?_,hd⟩
  intro F
  obtain ⟨w,⟨e⟩⟩ := classes F
  refine ⟨e.symm ⟨c⁻¹ • w, smul_inv_smul₀ hc w⟩,trivial,?_⟩
  intro f _
  apply e.injective
  rw [e.apply_symm_apply]
  apply Subtype.ext
  exact (inv_smul_smul₀ hc (e f).val).symm.trans
    (congrArg (fun z => c⁻¹ • z) (e f).property)

#print axioms actualBostTransferNonSplit
end Q484.HeightFull
