import Q484.HeightFull.ChosenSignedPointPeriod
import Q484.HeightFull.ChosenSignedPointModel

namespace Q484.Height
open Q484.Crystal Q484.CrystalFull Q484.HeightFull Q484.Geometry
open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
open scoped Classical PeriodPair CategoryTheory.MonObj
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    (e₀ : A.variety.left ⟶ space (Fin 3) K) (g₂ g₃ : K) [(markedShort g₂ g₃).IsElliptic]

theorem signed_point_short_bounds
    (input : ∀ σ : K →+* ℂ, letI := σ.toAlgebra
                            letI := vectorArchShortElliptic g₂ g₃ σ
                            VectorArchInput (A:=A) e₀ (markedShort g₂ g₃))
    (h4 : IsIntegral ℤ (markedShort g₂ g₃).a₄)
    (h6 : IsIntegral ℤ (markedShort g₂ g₃).a₆) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
      [DecidableEq F] (k : Type) [Field k] [DecidableEq k] (D : WeierstrassCurve k)
      (N : ℕ) (_ : 0 < N) (_ : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2),
      let E := (markedShort g₂ g₃).baseChange F
      ∀ e : killedBy N E.toAffine.Point ≃+ killedBy N D.toAffine.Point,
      ∃ b : D.toAffine.Point → F, JetModelSlopeLaw D E e b ∧
      ∀ (T : D.toAffine.Point), N • T = 0 → T ≠ 0 →
        let x := affineCoords E.toAffine (jetLabelPoint e T) false
        let y := affineCoords E.toAffine (jetLabelPoint e T) true
        ∀ i : Fin 3, IsIntegral ℤ (((12*N^4:ℕ):F) * ![x+E.b₂/12,2*y+E.a₁*x+E.a₃,b T] i) ∧
          ∀ j : F →+* ℂ, ‖j (![x+E.b₂/12,2*y+E.a₁*x+E.a₃,b T] i)‖ ≤ 2*(C*N)^3 := by
  obtain ⟨C,hC,arch⟩ := signed_point_short_arch e₀ g₂ g₃ input
  refine ⟨C,hC,?_⟩
  intro F _ _ _ _ k _ _ D N pos card E e
  obtain ⟨b,law,bd⟩ := arch F k D N pos card e
  refine ⟨b,law,?_⟩
  intro T ht nt x y i
  refine ⟨?_,fun j => bd b law j T ht nt i⟩
  refine signed_point_integral_model D E e pos card b law ?_ ?_ ?_
    (IsIntegral.map (algebraMap K F).toIntAlgHom h4)
    (IsIntegral.map (algebraMap K F).toIntAlgHom h6) T ht nt i
  all_goals
    simp only [E,WeierstrassCurve.baseChange,WeierstrassCurve.map,markedShort,map_zero]
    exact isIntegral_zero

#print axioms signed_point_short_bounds
end Q484.Height
