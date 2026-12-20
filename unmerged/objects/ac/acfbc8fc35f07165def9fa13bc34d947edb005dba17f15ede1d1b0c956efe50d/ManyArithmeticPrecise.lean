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
theorem many_arithmetic_precise {m₀ D₀ : ℕ → ℕ} (scale : PaperScale m₀ D₀) {k : ℕ} (hk : 0 < k)
    (gridExp a l e g : ℕ) (S : Type) [Fintype S] [DecidableEq S] :
    ∀ᶠ n in atTop, let m := m₀ n; let U := auxU k m; let r := m^(g+3)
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
      (entry cap price : ℝ) (hprice₀ : 0 ≤ price) (hpc : price ≤ cap) (hC : 1 ≤ cap) (hB : cap + 2 / (2:ℝ)^r ≤ entry)
      (hd : cap ≤ 2^r) (hentry : entry ≤ (2:ℝ)^(m^g))

      (P E τ : ℝ) (hp : (m:ℝ) ≤ P) (he : 0 ≤ E) (hτ : E+2 ≤ τ),
    let B := (2:ℝ)^(P*smoothR m^E)
    let ε := (2:ℝ)^(-(P*smoothR m^τ))
    ∀ (hprice : price ≤ B) (hb₀ : 1 ≤ B)
      (size : ∀ j : L, ∀ a b, ‖read a b (samples j.1.val j.2.1 (j.2.2.restrictScalars ℚ))‖ + 1 ≤ B)
      (model : ∀ j : L, RegisterModel H I₁ n₁ m₁ N₁ ℓ A r ρ entry cap ε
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
  have hU := ((scale.U_R k (↑(391:ℕ)) one_pos).trans
    ((scale.R_D 1 one_pos).trans (scale.D_m 1 one_pos))).bound one_pos
  have hR := (scale.U_R k (↑(100:ℕ)) one_pos).bound one_pos
  filter_upwards [many_arithmetic_approx scale hk gridExp a l e g S,
    disc_actual_card scale hk gridExp (a+l*e) (g+3) (Option (Letter S)),
    hU,hR,(smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 8)] with n solve cards hm hr hr₀
  intro m U r budget Γ H I₁ K F E₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ii hi _ p _ _ place _ _ N t h n₁ m₁ N₁ ℓ A ρ bits width Rows Cols ι hK hN hF hbits ht hgrid hw hι
    V G places _ read Y₀ conj samples L J Y planar hs hu hsU hwidth pack entry cap price hprice₀ hpc hC hB hd hentry
    P E τ hp he hτ B ε hprice hb₀ size model family legs system value
  have hR₀ : 8 ≤ smoothR m := hr₀
  have hRpos : 0 < smoothR m := smoothR_pos _
  have hp₀ : 0 ≤ P := (Nat.cast_nonneg _).trans hp
  have hp₁ : (U:ℝ)^391 ≤ P := by
    change ‖(U:ℝ) ^ ((391:ℕ):ℝ)‖ ≤ 1 * ‖(m:ℝ) ^ (1:ℝ)‖ at hm
    simp only [rpow_natCast, rpow_one, one_mul, Real.norm_eq_abs, abs_of_nonneg
      (by positivity : 0 ≤ (U:ℝ)^391), Nat.abs_cast] at hm
    exact hm.trans hp
  have hrt : (t:ℝ) ≤ smoothR m := by
    change ‖(U:ℝ) ^ ((100:ℕ):ℝ)‖ ≤ 1 * ‖smoothR m ^ (1:ℝ)‖ at hr
    simp only [rpow_natCast,rpow_one,one_mul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ (U:ℝ)^100),abs_of_pos hRpos] at hr
    exact (show (t:ℝ) ≤ (U:ℝ)^100 by exact_mod_cast ht).trans hr
  have herr : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by exact neg_nonpos.mpr (by positivity))
  obtain ⟨c,aux,hc,ha,hdim,hgap,hbase,build⟩ := solve ii hi p place N t h n₁ m₁ N₁ ℓ A ρ hK hN hF hbits ht hgrid hw hι
    read Y₀ conj planar hs hu hsU hwidth pack entry cap price hprice₀ hpc hC hB hd hentry B ε hb₀
    (by unfold ε; positivity) (fun j a b => (add_le_add le_rfl herr).trans (size j a b)) model
  refine ⟨c,aux,hc,ha,hdim,hgap,hbase,?_⟩
  intro lift hlift
  obtain ⟨s,c₀,herr₀,data⟩ := build lift hlift
  refine ⟨s,c₀,herr₀.trans ?_,data⟩
  have hf : Module.finrank ℚ F ≤ m^(a+l*e) := by
    rw [← Module.finrank_mul_finrank ℚ K F,pow_add,pow_mul]
    exact Nat.mul_le_mul hK (hF.trans (Nat.pow_le_pow_left hN _))
  obtain ⟨hc₀,_,_⟩ := cards (G := K) places bits t 0 (2*h+1) ((m)^(g+3))
    (word_places p place F) hf hbits ht hgrid le_rfl
  have hu₈ : 8 ≤ U := by exact_mod_cast (show (8:ℝ) ≤ U by linarith only [hu])
  have rows := (disc_card_tail hu₈ hbits ht hw hι hc₀).1
  have eq := Fintype.card_congr (legs.trans ((streamEntries bits width t).trans (groupLegs bits width t)).symm)
  rw [← eq] at rows
  have hpow (d : ℕ) (h : d ≤ 391) : (2:ℝ)^(U^d) ≤ (2:ℝ)^P := by
    rw [← Real.rpow_natCast,Nat.cast_pow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ((pow_le_pow_right₀ (by linarith only [hu] : 1 ≤ (U:ℝ)) h).trans hp₁)
  have hcard : (Fintype.card L:ℝ) ≤ (2:ℝ)^P := by
    refine le_trans ?_ (hpow 1 (by decide))
    rw [pow_one]
    exact_mod_cast (show Fintype.card L ≤ 2^U from hc₀)
  have htp : (t:ℝ) ≤ (2:ℝ)^P := by
    refine le_trans ?_ (hpow 100 (by decide))
    exact_mod_cast (show t ≤ 2^(U^100) from ht.trans Nat.lt_two_pow_self.le)
  exact many_arithmetic_accuracy hu hp₁ hR₀ he hrt htp hτ (Real.sqrt_nonneg _) (rows.trans (hpow 110 (by decide)))
    (Nat.cast_nonneg _) hcard hprice₀ hprice (zero_le_one.trans hb₀) le_rfl
end Q484.JointCrystal

