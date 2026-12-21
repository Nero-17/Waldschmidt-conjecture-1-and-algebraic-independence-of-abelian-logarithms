import Q484.HeightFull.MarkedOrbitAxis
namespace Q484.Height.ComplexFactor
open Q484.Crystal Q484.Smooth MarkedProjection Filter
open scoped Matrix
noncomputable section

variable {d : ℕ} {I : Type} [LinearOrder I] (idx : Fin d ≃ Col I (PairIndex I))

theorem orbitAxis_bound (M V : Matrix (Fin d) (Fin d) ℂ) :
    ∀ᶠ m : ℕ in atTop, 1 ≤ (m:ℝ) ∧
      (∀ i j, ‖M i j‖ ≤ (m:ℝ)) ∧ (∀ i j, ‖V i j‖ ≤ (m:ℝ)) := by
  have both (A : Matrix (Fin d) (Fin d) ℂ) :
      ∀ᶠ m : ℕ in atTop, ∀ i j, ‖A i j‖ ≤ (m:ℝ) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    exact tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  exact (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1:ℝ))).and
    ((both M).and (both V))

theorem orbitAxis_full (a : ℕ)
    (Ω : Matrix (Fin 2) (Fin 2) ℂ) (hΩ : Ω.det = twistTau)
    (b : I → Fin 2 → ℂ) (γ : PairIndex I → ℂ) (u : ℂ)
    (χ q : ∀ i, Labels (upperMarks (I:=I)) i → ℂ) :
    let A := algebraicMatrix ((modeColumns I).trans idx.symm) χ q
      (fullPeriods idx.symm Ω b γ) (columnFlip ∘ idx)
    let M := jetSymbol A
    ∃ V : Matrix (Fin d) (Fin d) ℂ, V * M = 1 ∧
      ∀ (F : Type) [Field F] (σ : F →+* ℂ),
        globalFullTransform (fun _ : Fin a => M) (fun x => σ (orbitAxis idx F a x)) =
        fun x => ∏ t, stopped idx.symm Ω b γ u (x t) := by
  have lift (r : ∀ i, Labels (upperMarks (I:=I)) i → ℂ) :
      ∃ y : PairIndex I → ℂ, r = centerExtend y := by
    refine ⟨fun p => r (.inl p.val.1) ⟨p.val.2,p.property⟩,?_⟩
    funext i j
    cases i with
    | inl i => rfl
    | inr i => exact Empty.elim j
  obtain ⟨χ',rfl⟩ := lift χ
  obtain ⟨q',rfl⟩ := lift q
  intro A M
  refine ⟨modeTau⁻¹ • Aᵀ,jetSymbol_inverse A (fullAlgebraic_unit idx.symm Ω b γ χ' q' hΩ),?_⟩
  intro F _ σ
  exact orbitAxis_transform idx σ a Ω hΩ b γ χ' q' u
#print axioms orbitAxis_bound
#print axioms orbitAxis_full
end
end Q484.Height.ComplexFactor
