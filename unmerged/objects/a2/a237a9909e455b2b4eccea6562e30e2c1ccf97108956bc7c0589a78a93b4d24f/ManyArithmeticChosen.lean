import Q484.SignedFull.RegisterMono
import Q484.JointCrystal.ManyArithmeticPrecise
import Q484.JointCrystal.ManyArithmeticApprox
import Q484.JointCrystal.ManyArithmeticAccuracy
import Q484.JointCrystal.ManyArithmeticExtension
import Q484.JointCrystal.ManyArithmeticOrbitMatrix
import Q484.SingleCrystal.ModelRoundMask
import Q484.Criterion.SlicePosition
open Q484.SingleCrystal Q484.HeightGrid Q484.Upper Q484.ExtensionsFull Q484.MovingCompare
set_option maxRecDepth 8192
namespace Q484.JointCrystal
open NumberField IsDedekindDomain Q484.CrystalFull Q484.Crystal Q484.Smooth Q484.Tensor Q484.Quant Q484.Scales Filter Q484.Readout Q484.Spectral Q484.Criterion Polynomial Real

set_option maxHeartbeats 6500000 in
theorem many_arithmetic_chosen {m₀ D₀ : ℕ → ℕ} (scale : PaperScale m₀ D₀) {k : ℕ} (hk : 0 < k)
    (gridExp a l e : ℕ) (S : Type) [Fintype S] [DecidableEq S] :
    ∀ᶠ n in atTop, let m := m₀ n; let U := auxU k m; let r := m^11
    let budget := (2:ℝ)^(-((U:ℝ)^390))
    ∀ {Γ : Type} {H I₁ K F E₁ : Type} [Fintype H] [DecidableEq H] [Fintype I₁] [DecidableEq I₁]
      [Field F] [NumberField F] [Field K] [NumberField K] [Algebra K F] [FiniteDimensional K F] [Algebra K ℂ] [IsScalarTower ℚ K F]
      [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
      (ii : K) (hi : ii^2 = -1) [DecidablePred (pairedProlongation (F := F) K)]
      (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
      (place : Ideal (RingOfIntegers K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
      (N t h n₁ m₁ N₁ ℓ A ρ : ℕ),
    let bits := m₁*ℓ
    let width := Fintype.card (sliceData n₁ m₁ N₁ ℓ)
    let Rows := sliceWords m₁ ℓ × sliceEndpoint n₁ m₁ N₁ ℓ
    let Cols := sliceEndpoint n₁ m₁ N₁ ℓ
    let ι := Fin A × (I₁ × H)
    ∀
      (hK : Module.finrank ℚ K ≤ m ^ a) (hN : N ≤ m ^ l) (hF : Module.finrank K F ≤ N ^ e)
      (hbits : bits ≤ U) (ht : t ≤ U^100) (hgrid : t*((0+1)*(2*h+1))+1 ≤ m^gridExp)
      (hw : width ≤ 2^U) (hι : Fintype.card ι + Fintype.card (Fin ρ) ≤ 2^(2*U)),
    let V := Ideal (RingOfIntegers F)
    let G := Option (Letter S) → Fin (t*((0+1)*(2*h+1))+1)
    let places := primesOverFinset place (RingOfIntegers F)
    ∀ [Nonempty ↥places] (read : Rows → Cols → E₁ →L[ℂ] ℂ)
      (Y₀ : V → (F →ₐ[ℚ] ℂ) → Words S h → E₁) 
      (conj : ∀ v ∈ places, ∀ (φ : F →ₐ[K] ℂ) a b w,
        read a b (Y₀ v (conjEmbedding (φ.restrictScalars ℚ)) w) =
          star (read a b (Y₀ v (φ.restrictScalars ℚ) w))),
    let samples := fun v (i : G) => manyWordSum i (Y₀ v)
    let L := ↥places × G × (F →ₐ[K] ℂ)
    let J := (Fin t → Rows) × (Fin t → Cols)
    let Y := fun lift : V → G → F => ∑ v ∈ places, ∑ i, ∑ τ ∈ Finset.univ.filter (pairedProlongation (F := F) K),
      τ (lift v i) • sampleTensorFrob read t (samples v i τ)
    ∀ (planar : PlanarInput Γ) (hs : 0 < bits) (hu : 40 ≤ (U:ℝ)) (hsU : (bits:ℝ) ≤ U)
      (hwidth : 0 < width) (pack : Packing bits width U A (Fintype.card I₁) (Fintype.card H) ρ)
      (P E τ br cr : ℝ) (hp : (m:ℝ) ≤ P) (he : 0 ≤ E) (hτ : E+3 ≤ τ)
      (hcost : br+cr+2 ≤ E) (hprice : P*smoothR m^(br+cr+2) ≤ (m:ℝ)^12),
    let B := (2:ℝ)^(P*smoothR m^E)
    let price := (2:ℝ)^(P*smoothR m^(br+cr+2))
    let cap := (2:ℝ)^((m:ℝ)^12)
    let ε := (2:ℝ)^(-(P*smoothR m^τ))
    ∀
      (size : ∀ j : L, ∀ a b, ‖read a b (samples j.1.val j.2.1 (j.2.2.restrictScalars ℚ))‖ ≤ B)
      (model : ∀ j : L, RegisterModel H I₁ n₁ m₁ N₁ ℓ A r ρ cap cap ε
        (fun a b => read a b (samples j.1.val j.2.1 (j.2.2.restrictScalars ℚ))))
,
    let family := planar.stations hs hu hsU
    let legs := (sliceEntries n₁ m₁ N₁ ℓ t).trans (groupLegs bits width t)
    let system := imageSystem family.chain width t
    let value := fun z : J → ℝ => ⨆ b, family.scale * (log ((system b).value (siteBasis bits width t)
      (fun j => (z (legs.symm j) : ℂ))) / log 2)

    ∃ c aux : ℝ, 0 ≤ c ∧ 0 ≤ aux ∧
      c + aux ≤ (bits:ℝ) + log width / log 2 + ((U:ℝ)^100)⁻¹ ∧ 1 ≤ (bits:ℝ) - 2*aux ∧
      let base := (t:ℝ) * ∑ i : Fin (bits+1), edgeExpense bits (stationAbscissa bits (U:ℝ)) (U:ℝ) c aux i.val
      0 ≤ base ∧ ∀ (lift : V → G → F), (∀ j : L, ‖j.2.2 (lift j.1.val j.2.1)‖ ≤ price) →
      ∃ (support : J → Finset ℤ) (coeff : J → ℤ → ℤ),
        let rounded := fun j => dyadicTrunc (support j) (coeff j) m
        ‖Y lift - traceVector rounded‖ ≤
          budget ∧
        Nonempty (ModelData J rounded (value rounded) base ((U:ℝ)^2)) := by
  filter_upwards [many_arithmetic_precise scale hk gridExp a l e 13 S,
    scale.m_top.eventually (eventually_ge_atTop 2),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 2)] with n solve hm hr
  intro m U r budget Γ H I₁ K F E₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ii hi _ p _ _ place _ _ N t h n₁ m₁ N₁ ℓ A ρ bits width Rows Cols ι hK hN hF hbits ht hgrid hw hι
    V G places _ read Y₀ conj samples L J Y planar hs hu hsU hwidth pack P E τ br cr hp he hτ hcost hprice
    B price cap ε size model
  have hm₂ : 2 ≤ m := hm
  have hr₂ : 2 ≤ smoothR m := hr
  have hp₁ : 1 ≤ P := (show (1:ℝ) ≤ m by exact_mod_cast (by omega : 1 ≤ m)).trans hp
  have hp₀ := zero_le_one.trans hp₁
  have hr₁ : 1 ≤ smoothR m := by linarith
  have hc : 1 ≤ cap := one_le_rpow (by norm_num) (by positivity)
  have hpc : price ≤ cap := rpow_le_rpow_of_exponent_le (by norm_num) hprice
  have hB : price ≤ B := rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hr₁ hcost) hp₀)
  have hB₁ : 1 ≤ B := one_le_rpow (by norm_num) (by positivity)
  have hlarge : B + 1 ≤ (2:ℝ)^(P*smoothR m^(E+1)) := by
    refine (add_le_add le_rfl hB₁).trans ?_
    unfold B
    rw [← two_mul]
    conv_lhs => lhs; rw [← Real.rpow_one (2:ℝ)]
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_add (by linarith : 0 < smoothR m),Real.rpow_one]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hz := one_le_mul_of_one_le_of_one_le hp₁ (one_le_rpow hr₁ he)
    nlinarith only [hz,hr₂]
  have hstep : m^12+1 ≤ m^13 := by
    rw [pow_succ]
    nlinarith only [hm₂,one_le_pow₀ (by omega : 1 ≤ m) (n:=12)]
  have hentry : cap + 2 / (2:ℝ)^(m^(13+3)) ≤ (2:ℝ)^(m^13) := by
    have hq := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hstep
    have h₀ : 2 / (2:ℝ)^(m^(13+3)) ≤ 1 := by
      rw [div_le_iff₀ (by positivity),one_mul]
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ m^(13+3) from one_le_pow₀ (by omega))
    refine (add_le_add le_rfl (h₀.trans hc)).trans ?_
    unfold cap
    rw [← Nat.cast_pow, Real.rpow_natCast,← mul_two]
    exact (pow_succ (2:ℝ) (m^12)).symm.le.trans hq
  have hd : cap ≤ (2:ℝ)^(m^(13+3)) := by
    unfold cap
    rw [← Nat.cast_pow,Real.rpow_natCast]
    exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by omega : 1 ≤ m) (by omega))
  exact solve ii hi p place N t h n₁ m₁ N₁ ℓ A ρ hK hN hF hbits ht hgrid hw hι
    read Y₀ conj planar hs hu hsU hwidth pack ((2:ℝ)^(m^13)) cap price (by unfold price; positivity)
    hpc hc hentry hd le_rfl P (E+1) τ hp (by linarith) (by linarith)
    (hB.trans ((le_add_of_nonneg_right zero_le_one).trans hlarge))
    (hB₁.trans ((le_add_of_nonneg_right zero_le_one).trans hlarge))
    (fun j a b => (add_le_add (size j a b) le_rfl).trans hlarge)
    (fun j => (model j).mono (Nat.pow_le_pow_right (by omega : 1 ≤ m) (by omega))
      ((le_add_of_nonneg_right (by positivity)).trans hentry) le_rfl le_rfl)
end Q484.JointCrystal


