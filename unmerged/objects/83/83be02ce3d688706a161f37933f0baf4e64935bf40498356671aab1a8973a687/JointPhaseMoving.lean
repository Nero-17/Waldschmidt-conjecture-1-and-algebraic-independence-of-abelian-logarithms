import Q484.Readout.SectionDirection
import Q484.Readout.GridJetValues
import Q484.Readout.SectionEval

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical Topology Matrix
namespace Q484.CrystalFull
open Q484.Spread Q484.Geometry Q484.Arch Q484.TangentBase Q484.Readout
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

variable {n : ℕ}

theorem joint_matrix_equiv (B : Matrix (Fin n) (Fin n) ℤ)
    (hB : IsUnit (B.map (Int.castRingHom ℂ)).det) :
    ∃ W : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ),
      (∀ z, W z = B.map (Int.castRingHom ℂ) *ᵥ z) ∧
      ∀ i, W (Pi.single i 1) = ∑ j, B j i • (Pi.single j 1 : Fin n → ℂ) := by
  let M := B.map (Int.castRingHom ℂ)
  have hi : Function.Injective (Matrix.toLin' M) :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det M).mpr hB)
  let W := LinearEquiv.ofBijective (Matrix.toLin' M)
    ⟨hi,(LinearMap.injective_iff_surjective.mp hi)⟩
  refine ⟨W,fun _ => rfl,?_⟩
  intro i
  funext k
  change (M *ᵥ Pi.single i (1 : ℂ)) k = _
  simp [Matrix.mulVec,dotProduct,Pi.single_apply,Finset.sum_apply,M,ite_mul,mul_ite,
    zsmul_eq_mul,eq_comm]

theorem joint_moving_chart {K F : Type} [Field K] [Field F] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (hU : IsAffineOpen C.U) (c : E.parameters (Fin n)) (good : chartGood c) :
    ∃ D : Fin n → Γ(E.total.left, C.U) → Γ(E.total.left, C.U),
      ∀ (B : Matrix (Fin n) (Fin n) ℤ), IsUnit (B.map (Int.castRingHom ℂ)).det →
      ∀ [Algebra K ℂ] (σ : F →ₐ[K] ℂ)
        (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
          fieldRows E.total ℂ), complexExponential E exp →
      ∀ (x : fieldRows E.total F)
        (hx : x.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U) (u : ρ),
      ∃ R : ℝ, 0 < R ∧ ∀ w : Fin n → ℂ, ‖w‖ < R →
        HasSum (fun k => σ (sectionJet C (fun i s => ∑ j, B j i • D j s)
          x hx (C.coord u) k) * ∏ j, w j ^ k j)
          (sectionAt C (C.coord u) (restrictPoints E.total (embeddingArrow σ) x +
            exp ((baseCoordinates ℂ c good).symm (B.map (Int.castRingHom ℂ) *ᵥ w)))) := by
  obtain ⟨D,hD⟩ := sectionDirections (E := E) C hU c good
  refine ⟨D,?_⟩
  intro B hB _ σ exp he x hx u
  obtain ⟨W,hW,hcol⟩ := joint_matrix_equiv B hB
  let t := (baseCoordinates ℂ c good).trans W.symm
  let D' := fun i s => ∑ j, B j i • D j s
  have hd (y : fieldRows E.total ℂ) (hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U)
      (s : Γ(E.total.left,C.U)) (i : Fin n) :
      Lie.eval _ _ (t.symm (Pi.single i 1)) ((translatedSectionChart C y hy s).germ ()) =
        sectionValue C.U (D' i s) y.toMul.left hy := by
    change Lie.eval _ _ ((baseCoordinates ℂ c good).symm (W (Pi.single i 1)))
      ((translatedSectionChart C y hy s).germ ()) = sectionRing C y.toMul hy (D' i s)
    rw [hcol]
    simp only [D',map_sum,map_zsmul,Finset.sum_apply,Pi.smul_apply,
      sectionRing_apply,hD y hy s]
  obtain ⟨R,hR,hs⟩ := sectionJet_hasSum C he t D' hd σ x hx (C.coord u)
  refine ⟨R,hR,fun w hw => ?_⟩
  rw [← hW]
  exact hs w hw

end Q484.CrystalFull
