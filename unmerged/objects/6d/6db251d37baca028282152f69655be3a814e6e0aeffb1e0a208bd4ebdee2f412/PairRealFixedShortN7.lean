import Q484.Crystal.PairFixedShortN7
import Q484.JointCrystal.Entry75AnchorUniform25
namespace Q484.Crystal
open Q484.JointCrystal Q484.MixedSlots Q484.CrystalFull NeroFirstCopy
set_option maxHeartbeats 2400000 in
theorem pairShortGeometryN7 {F Ω K D α : Type} [Field F] [NumberField F] [Field Ω]
    [Algebra F Ω] [DecidableEq Ω] [Algebra Ω ℂ] [Algebra F ℂ] [IsAlgClosed Ω] [CharZero Ω]
    [Field K] [CharZero K] [Algebra F K] [Ring D] [Algebra ℚ D] [DecidableEq α]
    (root : F) (hroot : root^2 = -3) (R : D →ₐ[ℚ] Frame K) (ζ j : D) (U : α → Frame K)
    (lattice : entry75LatticeExistence) (uniform : entry75ShortUniformization) (count : TraceTorsionCount.{0} 0)
    (W : Fin 3 → WeierstrassCurve.Affine F) [∀ l, (W l).IsElliptic] (i₀ : Fin 3)
    (h₁ : (W i₀).a₁ = 0) (h₂ : (W i₀).a₂ = 0) (h₄ : (W i₀).a₄ = 0)
    (geom : ∀ (d : ∀ l, CurveBetti (W l) Ω) (hi : ∀ l, LinearIndependent ℝ ![(d l).Λ (1,0),(d l).Λ (0,1)]),
      (∀ l, threeShiftParam d hi l) → (∀ l, 0 < ((d l).Λ (1,0) / (d l).Λ (0,1)).im) →
      (∀ l, (threeShiftPeriods d hi l).det = 2 * Real.pi * Complex.I) →
      ∀ i : α, let t : Finset α := {i}
      ∃ (r : Fin t.card ≃ ↥t) (P : Fin t.card → Frame ℂ) (P' : Fin t.card × Fin 4 → Frame ℂ)
        (A : Fin t.card × Fin 4 → Frame F) (B : Fin t.card × Fin 4 → Frame ℚ),
        (∀ l, (P l).det = 2 * Real.pi * Complex.I) ∧ (∀ l, (A l).det = 1) ∧ (∀ l, (B l).det = 1) ∧
        (∀ l, (A l).map (algebraMap F ℂ) * P l.1 = P' l * (B l).map (Rat.castHom ℂ)) ∧
        ∃ V : Fin t.card × Fin 4 → Frame K,
          (∀ l, V l * ((firstQuotientScale l.2 : F) • A l).map (algebraMap F K) = R (firstQuotientArrow (2*ζ+1) j l.2) * U (r l.1)) ∧
          firstFixedWindows V (2 * Real.pi * Complex.I) P' (threeShiftPeriods d hi i₀) A B (algebraMap F K)) :
      ∃ (W : Fin 3 → WeierstrassCurve.Affine F) (d : ∀ j, CurveBetti (W j) Ω)
        (hi : ∀ j, LinearIndependent ℝ ![(d j).Λ (1,0),(d j).Λ (0,1)])
        (i₀ : Fin 3) (u : ℂ), u^2+u+1 = 0 ∧ algebraMap F ℂ root = 1+2*u ∧
      pairCMShortEquationN6 d hi i₀ u ∧
      let P₀ := threeShiftPeriods d hi i₀
      ∀ i : α, let t : Finset α := {i}
      ∃ (r : Fin t.card ≃ ↥t) (δ : ℂ) (P : Fin t.card → Frame ℂ)
        (P' : Fin t.card × Fin 4 → Frame ℂ)
        (A : Fin t.card × Fin 4 → Frame F) (B : Fin t.card × Fin 4 → Frame ℚ)
,
        δ ≠ 0 ∧ (∀ l, (P l).det = δ) ∧ (∀ l, (A l).det = 1) ∧
        (∀ l, (B l).det = 1) ∧
        (∀ l, (A l).map (algebraMap F ℂ) * P l.1 = P' l * (B l).map (Rat.castHom ℂ)) ∧
        P₀.det = δ ∧
        ∃ V : Fin t.card × Fin 4 → Frame K,
          (∀ l, V l * ((firstQuotientScale l.2 : F) • A l).map (algebraMap F K) =
            R (firstQuotientArrow (2*ζ+1) j l.2) * U (r l.1)) ∧
          firstFixedWindows V δ P' P₀ A B (algebraMap F K) := by
  obtain ⟨d,hi,param,orient,det,_⟩ := entry75AnchorUniform25 Ω lattice uniform count W i₀ h₁ h₂ h₄
  let u := (algebraMap F ℂ root - 1) / 2
  have hs : (algebraMap F ℂ root)^2 = -3 := by
    rw [← map_pow, hroot, map_neg, map_ofNat]
  have hu : u^2+u+1 = 0 := by unfold u; linear_combination hs / 4
  have hw : algebraMap F ℂ root = 1+2*u := by unfold u; ring
  refine ⟨W,d,hi,i₀,u,hu,hw,entry75AnchorEquation25 d hi i₀ h₁ h₂ h₄ (param i₀) u,fun i => ?_⟩
  obtain ⟨r,P,P',A,B,hP,hA,hB,per,V,nat,win⟩ := geom d hi param orient det i
  exact ⟨r,2 * Real.pi * Complex.I,P,P',A,B,(det i₀).symm.trans_ne (threeShiftPeriods_det d hi i₀),hP,hA,hB,per,det i₀,V,nat,win⟩

#print axioms pairShortGeometryN7
end Q484.Crystal
