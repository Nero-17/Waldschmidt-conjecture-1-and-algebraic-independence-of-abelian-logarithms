import Q484.HeightFull.RankStopDivision
import Q484.HeightFull.RankStopProjection
import Q484.HeightFull.DivisionScaledLabel

namespace Q484.Height
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.HeightFull
open scoped CategoryTheory.MonObj

variable {I K M : Type} [LinearOrder I] [Field K] [Field M] [Algebra K M]
    {G G₀ : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G] [GrpObj G₀] [IsCommMonObj G₀]
local notation "O" => Over.mk (𝟙 (Spec (CommRingCat.of K)))
local notation "U" => Over.mk (fieldSpecMap K M)

theorem rankStopAction (r₀ : G ⟶ G₀) [IsMonHom r₀]
    (Rstar : schemePoints G O) (R₀ : schemePoints G₀ O) (hR : markedGroundMap r₀ Rstar = R₀)
    (N : ℕ) [NeZero N] {n₀ : ℕ} (cop : n₀.Coprime N)
    (Q : schemePoints G U)
    (hQ : N • Q = restrictPoints G (fieldPointArrow K M) (n₀ • Rstar))
    (e : killedBy N (schemePoints G U) ≃+ killedBy N (schemePoints G₀ U))
    (he : ∀ x, e x = torsionProjection N (mapFieldPoints r₀) x)
    (basis : killedBy N (schemePoints G U) ≃+ TorsionCoords I N) :
    ∃ (Q₀ : schemePoints G₀ U) (hQ₀ : N • Q₀ = restrictPoints G₀ (fieldPointArrow K M) R₀),
      columnLinear N _ Q hQ (fun g : M ≃ₐ[K] M => smul_extendPoints g (n₀ • Rstar)) basis =
        scaledColumnLinear N _ Q₀ hQ₀ (fun g : M ≃ₐ[K] M => smul_extendPoints g R₀)
          (e.symm.trans basis) (n₀ : ℤ) := by
  obtain ⟨Q',_,_,hd,hq⟩ := rankStopDivisionScheme r₀ Rstar cop Q hQ
  rw [hR] at hd
  refine ⟨mapFieldPoints r₀ Q', hd, ?_⟩
  have eq : (n₀ : ℤ) • mapFieldPoints r₀ Q' = mapFieldPoints r₀ Q := by
    rw [natCast_zsmul,hq]
  have hdiv := scaled_division_eq N _ _ hd (n₀ : ℤ)
  have fix := scaled_fixed _ (fun g : M ≃ₐ[K] M => smul_extendPoints g R₀) (n₀ : ℤ)
  rw [eq] at hdiv
  exact (rankStopProjection N (mapFieldPoints r₀) (mapFieldPoints_smul r₀) e he _ Q hQ
    (fun g : M ≃ₐ[K] M => smul_extendPoints g (n₀ • Rstar)) _ hdiv fix basis).trans (by
      unfold scaledColumnLinear
      congr 1
      exact eq.symm)

#print axioms rankStopAction
end Q484.Height

