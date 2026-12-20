import Q484.MixedSlots.ThreeGridZeroWholeWitnessN7
namespace Q484.MixedSlots
open Q484.FourierCut
open Q484.ChartPhysical Q484.Crystal Q484.CrystalFull Q484.Height Q484.Local Q484.Smooth
open Q484.Mixed Q484.Arch Q484.Division MvPolynomial
open scoped NumberField PeriodPair Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 7200
theorem threeGridZeroWholeCoordsN7 [DecidableEq ℂ] (periods : Finset PeriodPair)
    {ι σ F : Type} [Fintype ι] [Fintype σ] [Field F] [NumberField F]
    (c : ι → σ) (P W : σ → Polynomial F) (u : F) :
    ∃ bound : ℝ, 1 ≤ bound ∧ ∃ r : ℕ, ∃ R : ℝ, 0 < r ∧ 0 ≤ R ∧
    ∀ (D b : ℕ), 0 < b →
    let n := r^D*b
    let cost := R*(D:ℝ)
    0 < n ∧ Real.log n ≤ Real.log b + cost ∧
    ∀ {K L Ω V : Type} [Field K] [NumberField K] [Field L] [Algebra L K]
      [Algebra L ℂ] [Fintype V] (j : F →+* K) {d : ℕ}
      (J : ℕ) (r₁ r₂ : ι → Fin d → MvPolynomial V L) (g₂ : ι → L)
      (q : Ω → MvPolynomial (V ⊕ (ι × Fin 3)) L),
    let f := threeGridZeroRawF (K:=K) J r₁ r₂ g₂ q
    (∀ s, (f s).totalDegree ≤ D) →
    (∀ s, C (b:K)*f s ∈ jetIntegral _ (integralClosure ℤ K).toSubring) →
    ∀ (mass : ℝ), 0 ≤ mass →
    (∀ (φ : K →+* ℂ) s, Real.log (max 1 (simplexMass (MvPolynomial.map φ (f s)))) ≤ mass) →
        ∀ {κ : Type} [Field κ] [DecidableEq κ] [DecidableEq K] (N : ℕ), 0 < N → ∀ [NeZero N],
    ∀ (D₀ : ι → WeierstrassCurve κ) (E₀ : ι → WeierstrassCurve K)
      (e₀ : ∀ i, killedBy N (E₀ i).toAffine.Point ≃+ killedBy N (D₀ i).toAffine.Point),

    (∀ i, Nat.card {P : (D₀ i).toAffine.Point // N • P = 0} = N^2) →
    (∀ i (j : K →+* ℂ), ∃ L ∈ periods, ∃ π : ℂ →+ ((E₀ i).map j).toAffine.Point,
      (∀ u, π u = 0 ↔ u ∈ L.lattice) ∧
      (∀ u ∉ L.lattice,
        ℘[L] u = affineCoords ((E₀ i).map j).toAffine (π u) false + ((E₀ i).map j).b₂/12 ∧
        ℘'[L] u = 2*affineCoords ((E₀ i).map j).toAffine (π u) true +
          ((E₀ i).map j).a₁*affineCoords ((E₀ i).map j).toAffine (π u) false + ((E₀ i).map j).a₃) ∧
      Function.Surjective π) →
    (∀ i, IsIntegral ℤ (E₀ i).a₁ ∧ IsIntegral ℤ (E₀ i).a₂ ∧ IsIntegral ℤ (E₀ i).a₃ ∧
      IsIntegral ℤ (E₀ i).a₄ ∧ IsIntegral ℤ (E₀ i).a₆) →
    ∃ β₀ : ∀ i, (D₀ i).toAffine.Point → K,
    (∀ i, JetModelSlopeLaw (D₀ i) (E₀ i) (e₀ i) (β₀ i)) ∧
    ∀ (regular : (Fin d → Fin N) → Prop)
      (rep : (K ≃ₐ[L] K) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
      (σ₀ : K →ₐ[L] ℂ) (values : Multiplicative (Fin d → ZMod N) → ι × Fin 3 → K)
      (table coords : (Fin d → Fin N) → ι × Fin 3 → ℂ),
    (∀ x, regular x → table x = coords x) →
    (∀ x, ¬ regular x → table x = 0) →
    (∀ φ : K →ₐ[L] ℂ, ∀ γ : K ≃ₐ[L] K, (∀ z, σ₀ (γ z) = φ z) →
      ∀ y i, φ (values y i) = table (residuePoint ((rep γ).val.mulVec y.toAdd)) i) →
    let good := fun y : Multiplicative (Fin d → ZMod N) => regular (residuePoint y.toAdd)
    (∀ y, good y → ∀ i, ∃ T : (D₀ i).toAffine.Point, N • T = 0 ∧ T ≠ 0 ∧
      let p := jetLabelPoint (e₀ i) T
      let x := affineCoords (E₀ i).toAffine p false
      let v := affineCoords (E₀ i).toAffine p true
      ∀ l, coords (residuePoint y.toAdd) (i,l) = σ₀ (![β₀ i T, x + (E₀ i).b₂/12, 2*v + (E₀ i).a₁*x + (E₀ i).a₃] l)) →
    let raw := fun t => productJet J (fun y a =>
      MvPolynomial.map (eval₂Hom (algebraMap L K) (values y))
        (threeGridTaylor (threeGridManyFieldN6 r₁ r₂ g₂) (q t) a))
    let den : ℕ := n*(12*N^4)^D
    let arch := Real.exp (mass + cost)*(2*(bound*N)^3)^D
    0 < den ∧
    (∀ t i j m, IdealClears (Ideal.span {(den : 𝓞 K)}) ((raw t i j).coeff m)) ∧
    ∀ limit : ℝ,
      Real.log b + cost + (D:ℝ) * Real.log ((12*N^4 : ℕ):ℝ) +
        (mass + cost + (D:ℝ)*Real.log (2*(bound*N)^3)) ≤ limit * Real.log 2 →
      Real.log den + Real.log (max 1 arch) ≤ limit ∧
      jointEnvelope (fun x => ∃ t i j m, (raw t i j).coeff m = x)
        (Real.log den + Real.log (max 1 arch)) ∧
      ∀ t (φ : K →+* ℂ) i j m, ‖φ ((raw t i j).coeff m)‖ ≤ (2:ℝ)^limit := by
  obtain ⟨bound,hbound,r,R,hr,hR,flow⟩ := threeGridZeroWholeWitnessN7 periods c P W u
  refine ⟨bound,hbound,r,R,hr,hR,?_⟩
  intro D b hb n cost
  obtain ⟨hn,hlog,hall⟩ := flow D b hb
  refine ⟨hn,hlog,?_⟩
  intro K L Ω V _ _ _ _ _ _ j d J r₁ r₂ g₂ q f hf hi mass hmass hm
    κ _ _ _ N hN _ D₀ E₀ e₀ card uniform integral
  obtain ⟨β₀,law,all⟩ := hall j J r₁ r₂ g₂ q hf hi mass hmass hm
    N hN D₀ E₀ e₀ card uniform integral
  refine ⟨β₀,law,?_⟩
  intro regular rep σ₀ values table coords hc hzero read good label raw den arch
  have run := all regular rep σ₀ values table hzero read
  have hread (y : Multiplicative (Fin d → ZMod N)) (hy : good y) (i : ι) (l : Fin 3) :
      σ₀ (values y (i,l)) = coords (residuePoint y.toAdd) (i,l) := by
    have h := read σ₀ 1 (fun _ => rfl) y (i,l)
    rw [map_one, Units.val_one, Matrix.one_mulVec, hc _ hy] at h
    exact h
  obtain ⟨hden,clear,step⟩ := run (by
    intro y hy i
    obtain ⟨T,ht,nt,eq⟩ := label y hy i
    refine ⟨T,ht,nt,?_⟩
    intro p x v l
    exact σ₀.injective ((hread y hy i l).trans (eq l)))
  refine ⟨hden,clear,?_⟩
  intro limit budget
  have hcost : 0 ≤ cost := mul_nonneg hR (Nat.cast_nonneg _)
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N from hN)
  have hM : 1 ≤ 2*(bound*N)^3 :=
    one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hbound hN'))
  have harch : 1 ≤ arch := one_le_mul_of_one_le_of_one_le
    (Real.one_le_exp_iff.mpr (add_nonneg hmass hcost)) (one_le_pow₀ hM)
  have hd : 1 ≤ (den:ℝ) := by exact_mod_cast (show 1 ≤ den from hden)
  have hp : 0 < 2*(bound*N)^3 := zero_lt_one.trans_le hM
  have joint : Real.log den + Real.log (max 1 arch) ≤ limit * Real.log 2 := by
    rw [max_eq_right harch]
    unfold den arch
    rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_mul (Real.exp_pos _).ne' (pow_pos hp _).ne',
      Real.log_exp, Real.log_pow]
    exact (add_le_add (add_le_add hlog le_rfl) le_rfl).trans budget
  have hlog2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hpos : 0 ≤ limit := nonneg_of_mul_nonneg_left
    ((add_nonneg (Real.log_nonneg hd) (Real.log_nonneg (le_max_left _ _))).trans joint) hlog2
  have hlim := joint.trans (mul_le_of_le_one_right hpos
    (show Real.log 2 ≤ 1 by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]))
  refine ⟨hlim,step limit ?_⟩
  apply (Real.log_le_log_iff (zero_lt_one.trans_le harch) (by positivity)).mp
  rw [Real.log_rpow (by norm_num : (0:ℝ) < 2)]
  rw [max_eq_right harch] at joint
  exact (le_add_of_nonneg_left (Real.log_nonneg hd)).trans joint

#print axioms threeGridZeroWholeCoordsN7
end Q484.MixedSlots

