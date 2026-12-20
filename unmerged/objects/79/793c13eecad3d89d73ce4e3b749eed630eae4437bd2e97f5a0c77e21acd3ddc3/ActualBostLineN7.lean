import Q484.HeightFull.ActualBostTransferNonSplit
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
variable {K : Type} [Field K] [CharZero K] {A : AbelianVariety K}
  (E : VectorExtension A) (L : Type) [Field L] [Algebra K L]
  [IsAlgClosed L] [Algebra.IsAlgebraic K L]
theorem actualBostLineN7 {V : Type} [AddCommGroup V] [Module L V]
    (hd : E.degree = 1) (coord : V ≃ₗ[L] L) (c : V)
    (zero : c = 0 → actualBostSection E L)
    (classes : ∀ F : VectorExtension A, ∃ (w : Fin F.degree → V)
      (k : ActualArrowOver E F L → Fin F.degree → L), Function.Injective k ∧
      ∀ a, (∃ f, k f = a) ↔ ∀ i, a i • c = w i) :
    actualBostLineComparison E L := by
  classical
  refine ⟨hd,coord c,fun h => zero (coord.injective (h.trans (map_zero coord).symm)),?_⟩
  intro F
  obtain ⟨w,k,inj,im⟩ := classes F
  refine ⟨fun i => coord (w i),?_⟩
  have eqn (a : Fin F.degree → L) : (∃ f, k f = a) ↔ coord c • a = fun i => coord (w i) := by
    rw [im, funext_iff]
    apply forall_congr'
    intro i
    change a i • c = w i ↔ coord c * a i = coord (w i)
    have hh : coord (a i • c) = coord (w i) ↔ a i • c = w i := coord.injective.eq_iff
    rw [← hh, map_smul, smul_eq_mul, mul_comm]
  let g : ActualArrowOver E F L → {a : Fin F.degree → L // coord c • a = fun i => coord (w i)} := fun f => ⟨k f,(eqn _).mp ⟨f,rfl⟩⟩
  refine ⟨Equiv.ofBijective g ⟨fun _ _ h => inj (congrArg Subtype.val h),?_⟩⟩
  intro a
  obtain ⟨f,h⟩ := (eqn a.val).mpr a.property
  exact ⟨f,Subtype.ext h⟩
#print axioms actualBostLineN7
end Q484.HeightFull
