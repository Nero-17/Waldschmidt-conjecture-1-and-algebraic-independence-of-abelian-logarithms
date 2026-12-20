import Q484.Readout.SectionDirection
import Q484.Readout.GridJetValues
import Q484.Readout.SectionEval

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical Topology Matrix
namespace Q484.CrystalFull
open Q484.Spread Q484.Geometry Q484.Arch Q484.TangentBase Q484.Readout
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

theorem joint_rect_chart {K F : Type} [Field K] [Field F] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (hU : IsAffineOpen C.U) {n : ℕ} (c : E.parameters (Fin n)) (good : chartGood c) :
    ∃ D : Fin n → Γ(E.total.left, C.U) → Γ(E.total.left, C.U),
      ∀ {d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ),
      ∀ [Algebra K ℂ] (σ : F →ₐ[K] ℂ)
        (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
          fieldRows E.total ℂ), complexExponential E exp →
      ∀ (x : fieldRows E.total F)
        (hx : x.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U) (u : ρ),
      ∃ R : ℝ, 0 < R ∧ ∀ w : Fin d → ℂ, ‖w‖ < R →
        HasSum (fun k => σ (sectionJet C (fun i s => ∑ j, B j i • D j s)
          x hx (C.coord u) k) * ∏ j, w j ^ k j)
          (sectionAt C (C.coord u) (restrictPoints E.total (embeddingArrow σ) x +
            exp ((baseCoordinates ℂ c good).symm (B.map (Int.castRingHom ℂ) *ᵥ w)))) := by
  obtain ⟨D,hD⟩ := sectionDirections (E := E) C hU c good
  refine ⟨D,?_⟩
  intro d B _ σ exp he x hx u
  let y := restrictPoints E.total (embeddingArrow σ) x
  let t := baseCoordinates ℂ c good
  let M := Matrix.toLin' (B.map (Int.castRingHom ℂ))
  let D' := fun i s => ∑ j, B j i • D j s
  have hy := chartOrbit_mem C σ x hx
  have ha : AnalyticAt ℂ (fun z => sectionAt C (C.coord u) (y + exp (t.symm z))) (M 0) := by
    rw [map_zero]
    exact sectionAt_analytic C he t y hy _
  refine algebraicJet_series σ.toRingHom D' (fun a => sectionValue C.U a x.toMul.left hx)
    (fun s z => sectionAt C s (y + exp (t.symm (M z)))) ?_ ?_ (C.coord u)
    (ha.comp (M.toContinuousLinearMap.analyticAt 0))
  · intro a
    simp only [map_zero,add_zero,sectionAt,y,dif_pos hy]
    exact sectionValue_embedding σ.toRingHom C.U a x.toMul.left hx
  intro z s
  filter_upwards [sectionAt_directional C he t y hy D hD (M z) s] with a h
  simp only [map_smul] at h ⊢
  suffices hsum : ∀ p : fieldRows E.total ℂ,
      (∑ i, z i * sectionAt C (D' i s) p) =
      ∑ j, M z j * sectionAt C (D j s) p by
    rw [hsum]
    exact h
  intro p
  by_cases hp : p.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U
  · have hv (i : Fin d) : sectionAt C (D' i s) p =
        ∑ j, (B j i : ℂ) * sectionAt C (D j s) p := by
      simp only [sectionAt,dif_pos hp,← sectionRing_apply C p.toMul hp,D',map_sum,
        map_zsmul]
      simp only [zsmul_eq_mul]
    simp only [hv,Finset.mul_sum,M,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,
      Matrix.map_apply,Int.coe_castRingHom,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  · have hz (a : Γ(E.total.left,C.U)) : sectionAt C a p = 0 := dif_neg hp
    simp only [hz,mul_zero,Finset.sum_const_zero]

end Q484.CrystalFull
