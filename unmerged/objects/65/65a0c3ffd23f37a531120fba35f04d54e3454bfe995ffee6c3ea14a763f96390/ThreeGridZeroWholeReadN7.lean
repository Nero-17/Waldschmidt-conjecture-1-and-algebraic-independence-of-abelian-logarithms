import Q484.MixedSlots.ThreeGridZeroWholePatchedN7
namespace Q484.MixedSlots
open Q484.FourierCut
open Q484.ChartPhysical Q484.Crystal Q484.CrystalFull Q484.Height Q484.Local Q484.Smooth
open Q484.Mixed Q484.Arch Q484.Division MvPolynomial
open scoped NumberField PeriodPair Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 7200
theorem threeGridZeroWholeReadN7 [DecidableEq ℂ] (periods : Finset PeriodPair)
    {ι σ F : Type} [Fintype ι] [Fintype σ] [Field F] [NumberField F]
    (c : ι → σ) (P W : σ → Polynomial F) (u : F) :
    ∃ bound : ℝ, 1 ≤ bound ∧ ∃ r : ℕ, ∃ R : ℝ, 0 < r ∧ 0 ≤ R ∧
    ∀ (D b : ℕ), 0 < b →
    let n := r^D*b
    let cost := R*(D:ℝ)
    0 < n ∧ Real.log n ≤ Real.log b + cost ∧
    ∀ {K A L Ω V : Type} [Field K] [NumberField K] [Field L] [Algebra L K]
      [DecidableEq A] [Fintype V] (j : F →+* K) {d : ℕ}
      (J : ℕ) (r₁ r₂ : ι → Fin d → MvPolynomial V L) (g₂ : ι → L)
      (q : Ω → MvPolynomial (V ⊕ (ι × Fin 3)) L),
    let f := threeGridZeroRawF (K:=K) J r₁ r₂ g₂ q
    (∀ s, (f s).totalDegree ≤ D) →
    (∀ s, C (b:K)*f s ∈ jetIntegral _ (integralClosure ℤ K).toSubring) →
    ∀ (mass : ℝ), 0 ≤ mass →
    (∀ (φ : K →+* ℂ) s, Real.log (max 1 (simplexMass (MvPolynomial.map φ (f s)))) ≤ mass) →
        ∀ {κ : Type} [Field κ] [DecidableEq κ] [DecidableEq K] (N : ℕ), 0 < N →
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
    ∀ (good : A → Prop) (values : A → ι × Fin 3 → K),
    (∀ y, ¬ good y → ∀ a, values y a = 0) →
    (∀ y, good y → ∀ i, ∃ T : (D₀ i).toAffine.Point, N • T = 0 ∧ T ≠ 0 ∧
      let p := jetLabelPoint (e₀ i) T
      let x := affineCoords (E₀ i).toAffine p false
      let v := affineCoords (E₀ i).toAffine p true
      ∀ l, values y (i,l) = ![β₀ i T, x + (E₀ i).b₂/12, 2*v + (E₀ i).a₁*x + (E₀ i).a₃] l) →
    let raw := fun t => productJet J (fun y a =>
      MvPolynomial.map (eval₂Hom (algebraMap L K) (values y))
        (threeGridTaylor (threeGridManyFieldN6 r₁ r₂ g₂) (q t) a))
    let den : ℕ := n*(12*N^4)^D
    let arch := Real.exp (mass + cost)*(2*(bound*N)^3)^D
    0 < den ∧
    (∀ t i j m, IdealClears (Ideal.span {(den : 𝓞 K)}) ((raw t i j).coeff m)) ∧
    ∀ limit : ℝ, arch ≤ (2:ℝ)^limit →
    jointEnvelope (fun x => ∃ t i j m, (raw t i j).coeff m = x)
      (Real.log den + Real.log (max 1 arch)) ∧
    ∀ t (φ : K →+* ℂ) i j m, ‖φ ((raw t i j).coeff m)‖ ≤ (2:ℝ)^limit := by
  obtain ⟨bound,hbound,r,R,hr,hR,flow⟩ := threeGridZeroWholePatchedN7 periods c P W u
  refine ⟨bound,hbound,r,R,hr,hR,?_⟩
  intro D b hb n cost
  obtain ⟨hn,hlog,hall⟩ := flow D b hb
  refine ⟨hn,hlog,?_⟩
  intro K A L Ω V _ _ _ _ _ _ j d J r₁ r₂ g₂ q f hf hi mass hmass hm
    κ _ _ _ N hN D₀ E₀ e₀ card uniform integral
  obtain ⟨β₀,law,all⟩ := hall (A:=A) j J r₁ r₂ g₂ q hf hi mass hmass hm
    N hN D₀ E₀ e₀ card uniform integral
  refine ⟨β₀,law,?_⟩
  intro good values bad read
  let points := fun (y : A) (i : ι) =>
    if h : good y then Classical.choose (read y h i) else 0
  have ht (y : A) (i : ι) : N • points y i = 0 := by
    by_cases h : good y
    · simpa only [points, dif_pos h] using (Classical.choose_spec (read y h i)).1
    · simp [points, h]
  have price := all points ht
  let z := fun (y : A) (a : ι × Fin 3) =>
    if points y a.1 = 0 then (0 : K) else
    let p := jetLabelPoint (e₀ a.1) (points y a.1)
    let x := affineCoords (E₀ a.1).toAffine p false
    let v := affineCoords (E₀ a.1).toAffine p true
    ![x + (E₀ a.1).b₂/12, 2*v + (E₀ a.1).a₁*x + (E₀ a.1).a₃, β₀ a.1 (points y a.1)] a.2
  have eq : values = fun y (a : ι × Fin 3) => z y (a.1, (![2,0,1] : Fin 3 → Fin 3) a.2) := by
    funext y a
    obtain ⟨i,l⟩ := a
    by_cases h : good y
    · obtain ⟨_,hne,hl⟩ := Classical.choose_spec (read y h i)
      rw [hl l]
      simp only [z, points, dif_pos h, if_neg hne]
      fin_cases l <;> rfl
    · rw [bad y h]
      simp [z, points, h]
  rw [eq]
  exact price
theorem threeGridZeroWholeBadN7 {L K ι : Type} [Field L] [Field K]
    [Algebra L K] [Algebra L ℂ] {d N : ℕ} [NeZero N]
    (rep : (K ≃ₐ[L] K) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (σ : K →ₐ[L] ℂ) (regular : (Fin d → Fin N) → Prop)
    (values : Multiplicative (Fin d → ZMod N) → ι × Fin 3 → K)
    (c : (Fin d → Fin N) → ι × Fin 3 → ℂ)
    (hzero : ∀ x, ¬ regular x → c x = 0)
    (read : ∀ φ : K →ₐ[L] ℂ, ∀ γ : K ≃ₐ[L] K, (∀ z, σ (γ z) = φ z) →
      ∀ y : Multiplicative (Fin d → ZMod N), ∀ i,
        φ (values y i) = c (residuePoint ((rep γ).val.mulVec y.toAdd)) i) :
    ∀ y : Multiplicative (Fin d → ZMod N), ¬ regular (residuePoint y.toAdd) →
      ∀ i, values y i = 0 := by
  intro y hy i
  apply σ.injective
  have he := read σ 1 (fun _ => rfl) y i
  rw [map_one, Units.val_one, Matrix.one_mulVec, hzero _ hy] at he
  rw [map_zero]
  exact he

#print axioms threeGridZeroWholeBadN7
#print axioms threeGridZeroWholeReadN7
end Q484.MixedSlots
