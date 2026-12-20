import Q484.CrystalFull.JetDirectionRadius

namespace Q484.CrystalFull
variable {I σ K : Type*} [Fintype I] [Field K]

noncomputable def polynomialField (v : I → MvPolynomial I K) :
    Derivation K (MvPolynomial I K) (MvPolynomial I K) :=
  ∑ i, v i • MvPolynomial.pderiv i

@[simp] theorem polynomialField_X (v : I → MvPolynomial I K) (i : I) :
    polynomialField v (MvPolynomial.X i) = v i := by
  classical
  let ev : Derivation K (MvPolynomial I K) (MvPolynomial I K) →+ MvPolynomial I K :=
    ⟨⟨fun D => D (MvPolynomial.X i),rfl⟩,fun _ _ => rfl⟩
  change ev (polynomialField v) = _
  rw [polynomialField,map_sum]
  simp [ev,Derivation.smul_apply,MvPolynomial.pderiv_X,Pi.single_apply]

end Q484.CrystalFull

namespace Q484.CrystalFull
variable {I σ K : Type*} [Finite I] [Finite σ] [NormedField K] [CharZero K] [IsUltrametricDist K]

theorem finite_direction_bounds (D : σ → Derivation K (MvPolynomial I K) (MvPolynomial I K)) :
    ∃ (R : ℝ) (k : ℕ), 0 ≤ R ∧ (∀ j i d, ‖(D j (MvPolynomial.X i)).coeff d‖ ≤ R) ∧
      ∀ j i, (D j (MvPolynomial.X i)).totalDegree ≤ 1+k := by
  classical
  let P (p : σ × I) := D p.1 (MvPolynomial.X p.2)
  let s := Set.range P
  have sf : s.Finite := Set.finite_range _
  obtain ⟨k,hk⟩ := (sf.image MvPolynomial.totalDegree).bddAbove
  have norms := sf.biUnion (fun p _ => p.support.finite_toSet.image (fun d => ‖p.coeff d‖))
  obtain ⟨R,hR⟩ := norms.bddAbove
  refine ⟨max 0 R,k,le_max_left _ _,?_,fun j i =>
    (hk (Set.mem_image_of_mem _ (Set.mem_range_self (f := P) (j,i)))).trans (Nat.le_add_left _ _)⟩
  intro j i d
  by_cases hd : (D j (MvPolynomial.X i)).coeff d = 0
  · rw [hd,norm_zero]; exact le_max_left _ _
  apply le_trans _ (le_max_right 0 R)
  apply hR
  exact Set.mem_biUnion (Set.mem_range_self (f := P) (j,i))
    (Set.mem_image_of_mem _ (MvPolynomial.mem_support_iff.mpr hd))

open MvPowerSeries

theorem finite_direction_radius (D : σ → Derivation K (MvPolynomial I K) (MvPolynomial I K))
    {ρ A : ℝ} (hr : 0 < ρ) (ha : 1 ≤ A) :
    ∃ δ : ℝ, ∃ hδ : 0 < δ, δ ≤ 1 ∧ ∀ g : I → MvPowerSeries (Option σ) K,
      (∀ j i, pderiv (some j) (g i) = MvPolynomial.aeval g (D j (MvPolynomial.X i))) →
      (∀ i n, ‖coeff (Finsupp.single none n) (g i)‖ * ρ^n ≤ A) →
      ∀ i, (mixedJetRadius ρ δ hr hδ).Bound (g i) A := by
  obtain ⟨R,k,hR,h,hd⟩ := finite_direction_bounds D
  exact jet_radius_exists D hr ha hR h hd

end Q484.CrystalFull


