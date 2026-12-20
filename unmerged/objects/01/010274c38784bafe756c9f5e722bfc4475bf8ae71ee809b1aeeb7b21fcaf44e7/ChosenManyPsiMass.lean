import Q484.HeightFull.ChosenManyPsiSeries
import Q484.SignedFull.DirectPsiChartUniform
namespace Q484.Signed.Direct
open Q484.HeightDisk
section
open Q484.HeightGrid Q484.Height.MarkedProjection Q484.Crystal Q484.Smooth MvPolynomial
variable {F I J : Type} [Field F] [CharZero F] {K : PsiAxis I → Type}
theorem psiManyChartSeries_radius (φ : F →+* ℂ) (g₂ : I → F) (n₀ : ℕ) (row col : J → I)
    (u : I → PowerSeries F) (e : Sigma K ≃ J) (p : MvPolynomial (Unit × P K) F)
    (H : ℕ) {B : ℝ} (hb : 0 < B)
    (h : ∀ i k, k ≤ H →
      psiLayerMass φ (psiSubstitution row col (fun i => directPsiShift n₀ (g₂ i) i)
        (fun j => psiCorrection (g₂ (row j)) n₀ row col (u (row j)) j) i) k ≤ B^k) :
    psiRadiusMass φ (psiManyChartSeries g₂ n₀ row col u e p) (2*B)⁻¹ H ≤
      simplexMass (MvPolynomial.map φ p) * 2^p.totalDegree := by
  refine (psiRadiusMass_eval φ _ H (by positivity : 0 ≤ (2*B)⁻¹)
    (psiSubstitution row col (fun i => directPsiShift n₀ (g₂ i) i) (fun j => psiCorrection (g₂ (row j)) n₀ row col (u (row j)) j))
    (fun i => psiRadiusMass_le_two φ _ (by positivity) H (h i) (le_of_eq (by field_simp))) (psiChartPoly e p)).trans ?_
  · exact mul_le_mul (psiChartPoly_mass e φ p)
      (pow_le_pow_right₀ (by norm_num) (psiChartPoly_degree e p)) (by positivity)
        (simplexMass_nonneg _)
set_option maxHeartbeats 1000000 in
theorem psiManyChartSeries_mass (φ : F →+* ℂ) (g₂ : I → F) (n₀ : ℕ) (row col : J → I)
    (u : I → PowerSeries F) (e : Sigma K ≃ J) (p : MvPolynomial (Unit × P K) F)
    {B : ℝ} (hb : 1 ≤ B) (hn : ∀ i, (8 + ‖φ (g₂ i/2)‖) * n₀ + n₀ ≤ B)
    (hk : ∀ i, psiHKernelBound φ (g₂ i) ≤ B)
    (hu : ∀ i h, ‖φ (PowerSeries.coeff h (u i))‖ ≤ B^h)
    (hv : ∀ i h, ‖φ (PowerSeries.coeff h (u i)⁻¹)‖ ≤ B^h)
    (h : ℕ) (t : MarkParam I J →₀ ℕ) :
    simplexMass (MvPolynomial.map φ (chosenTotalCoeff (psiManyChartSeries g₂ n₀ row col u e p) h t)) ≤
      simplexMass (MvPolynomial.map φ p) * 2^p.totalDegree * (128*B)^h := by
  have hw (i : I) (r : Fin 3) (k : ℕ) :
      psiLayerMass φ (directPsiShift (J:=J) n₀ (g₂ i) i r) k ≤ B^k :=
    (directPsiShift_mass φ n₀ (g₂ i) i r k).trans (pow_le_pow_left₀ (by positivity) (hn i) k)
  have hker (i : I) (k : ℕ) : simplexMass (MvPolynomial.map φ (psiHKernel (g₂ i) k)) ≤ B^(k+1) := by
    refine (psiHKernel_mass φ (g₂ i) k).trans (pow_le_pow_left₀ ?_ (hk i) _)
    unfold psiHKernelBound
    exact add_nonneg zero_le_one (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => simplexMass_nonneg _))

  have h8 : ∀ k : ℕ, B^k ≤ (8*B)^k := fun _ => pow_le_pow_left₀ (by linarith) (by linarith) _
  have ht (j : J) (s : Bool) (k : ℕ) :
      psiLayerMass φ (psiCorrection (g₂ (row j)) n₀ row col (u (row j)) j s) k ≤ (64*B)^k := by
    rw [show 64*B = 8*(8*B) by ring]
    have hn' : (n₀:ℝ) ≤ B := le_trans (le_add_of_nonneg_left (by positivity)) (hn (row j))
    exact psiCorrection_mass φ (g₂ (row j)) n₀ row col (u (row j)) j s (by linarith) (by linarith)
      (psiHExponent_mass_eight φ (g₂ (row j)) _ _ hb (hw (row j)) (hker (row j)))
      (fun i => (hu (row j) i).trans (h8 i)) (fun i => (hv (row j) i).trans (h8 i)) k
  rw [show 128*B = 2*(64*B) by ring]
  refine psiRadiusMass_coeff φ _ (by linarith : 0 < 2*(64*B))
    (psiManyChartSeries_radius φ g₂ n₀ row col u e p h (by linarith : 0 < 64*B) ?_) le_rfl t
  intro i k _
  refine psiSubstitution_mass φ row col _ _ (by linarith : 0 ≤ 64*B) ?_ ht ?_ i k
  · exact fun a r l => (hw a r l).trans (pow_le_pow_left₀ (by linarith) (by linarith) _)
  · exact fun j l => (psiInverse_mass φ _ _ hb (hw (row j) 1) l).trans
      (pow_le_pow_left₀ (by linarith) (by linarith) _)
end
open PowerSeries Q484.HeightGrid Q484.Height.MarkedProjection Q484.Crystal Q484.Smooth
set_option maxHeartbeats 2200000 in
theorem psiManyChartSeries_uniform {I : Type} [Fintype I] (E : I → WeierstrassCurve ℚ)
    (W T : I → PowerSeries ℚ) (hw : ∀ i, LongWEquation (E i) (W i))
    (hflow : ∀ i, derivative (X*T i) = subst (X*T i) (longField (E i) (W i))) (n₀ : ℕ) :
    let u := fun i => scalarSeries (longX (W i)⁻¹ (T i) (E i).b₂)
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ {F J : Type} [Field F] [CharZero F] {K : PsiAxis I → Type}
      (φ : F →+* ℂ) (row col : J → I) (e : Sigma K ≃ J) (p : MvPolynomial (Unit × P K) F)
      (h : ℕ) (t : MarkParam I J →₀ ℕ),
      simplexMass (MvPolynomial.map φ (chosenTotalCoeff
        (psiManyChartSeries (fun i => algebraMap ℚ F ((E i).c₄/12)) n₀ row col
          (fun i => PowerSeries.map (algebraMap ℚ F) (u i)) e p) h t)) ≤
        simplexMass (MvPolynomial.map φ p) * 2^p.totalDegree * C₀^h := by
  intro u
  choose B hB h using fun i => psiLongScalar_uniform (E i) (W i) (T i) (hw i) (hflow i)
  let D := fun i => max (B i) (max ((8 + ‖algebraMap ℚ ℂ ((E i).c₄/12) / 2‖) * n₀ + n₀)
    (psiHKernelBound (algebraMap ℚ ℂ) ((E i).c₄/12)))
  obtain ⟨M,hM⟩ := (Set.finite_range D).bddAbove
  have hle (i : I) : D i ≤ max 1 M := (hM (Set.mem_range_self i)).trans (le_max_right _ _)
  have hBD (i : I) : B i ≤ max 1 M := (le_max_left _ _).trans (hle i)
  have h1 : 1 ≤ max 1 M := le_max_left _ _
  refine ⟨128*max 1 M,by linarith,?_⟩
  intro F J _ _ K φ row col e p j t
  refine psiManyChartSeries_mass φ _ _ _ _ _ _ _ h1 ?_ ?_ ?_ ?_ j t
  · intro i
    rw [map_div₀,map_ofNat,← RingHom.comp_apply,
      Subsingleton.elim (φ.comp (algebraMap ℚ F)) (algebraMap ℚ ℂ)]
    exact (le_max_left _ _).trans ((le_max_right _ _).trans (hle i))
  · intro i
    rw [psiHKernelBound_rat]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans (hle i))
  · intro i k
    exact ((h i φ).2.1 k).trans (pow_le_pow_left₀ (zero_le_one.trans (hB i)) (hBD i) k)
  · intro i k
    exact ((h i φ).2.2 k).trans (pow_le_pow_left₀ (zero_le_one.trans (hB i)) (hBD i) k)
#print axioms psiManyChartSeries_uniform
end Q484.Signed.Direct
