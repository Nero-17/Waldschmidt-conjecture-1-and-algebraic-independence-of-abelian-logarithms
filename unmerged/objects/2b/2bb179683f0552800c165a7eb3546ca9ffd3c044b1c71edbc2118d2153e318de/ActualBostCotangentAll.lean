import Q484.HeightFull.ActualBostCotangentValue

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L] [CharZero L]
  [IsAlgClosed L] [Algebra.IsAlgebraic K L] {A : AbelianVariety K}
  {E F : VectorExtension A}

def actualBostAll (u : ActualArrowOver E F L) (b : Fin F.degree → L) : Prop :=
  ∀ (T : Over (Spec (.of K))) (s : T ⟶ Over.mk (fieldSpecMap K L)) (z : Γ(T.left,⊤)),
    F.kernel T (fun i => z * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b i))) =
      Additive.ofMul (u.app s (E.kernel T (fun _ => z)).toMul)

variable (allLin : ∀ {E F : VectorExtension A} (u : ActualArrowOver E F L), ∃ b, actualBostAll u b)
include allLin in
theorem actualBostAllIff (u : ActualArrowOver E F L) (b : Fin F.degree → L) :
    actualBostAll u b ↔ actualBostValue u b := by
  have toVal (d : Fin F.degree → L) (h : actualBostAll u d) : actualBostValue u d := by
    intro c
    simpa using h _ (𝟙 _) ((Scheme.ΓSpecIso (.of L)).inv c)
  refine ⟨toVal b,fun h => ?_⟩
  obtain ⟨d,hd⟩ := allLin u
  rw [actualBostValueUnique u h (toVal d hd)]
  exact hd

include allLin in
theorem actualBostCotangentAll
    {H : Type*} [AddCommGroup H] [Module L H] [FiniteDimensional L H]
    (dim : Module.finrank L H = 1)
    (v : ∀ E : VectorExtension A, L →ₗ[L] H)
    (split : ∀ E : VectorExtension A, E.degree = 1 → v E 1 = 0 → actualBostSection E L)
    (classes : ∀ E : VectorExtension A, E.degree = 1 → ∀ F : VectorExtension A,
      ∃ w : Fin F.degree → H, ∀ b : Fin F.degree → L, (v E ∘ b = w) ↔
        ∃ u : ActualArrowOver E F L, actualBostAll u b)
    (rigid : ∀ E : VectorExtension A, E.degree = 1 → ∀ (F : VectorExtension A)
      (u z : ActualArrowOver E F L) b, actualBostAll u b → actualBostAll z b → u = z) :
    ∀ E : VectorExtension A, E.degree = 1 → actualBostLineComparison E L := by
  apply actualBostCotangentValue dim (fun E => v E 1) split
  · intro E hd F
    obtain ⟨w,h⟩ := classes E hd F
    refine ⟨w,fun b => ?_⟩
    simp only [← actualBostAllIff allLin, ← h b, funext_iff, Function.comp_apply]
    have formula (a : L) : a • v E 1 = v E a := by
      rw [← map_smul, smul_eq_mul, mul_one]
    simp only [formula]
  · intro E hd F u z b hu hz
    exact rigid E hd F u z b ((actualBostAllIff allLin u b).mpr hu) ((actualBostAllIff allLin z b).mpr hz)

#print axioms actualBostCotangentAll
end Q484.HeightFull

