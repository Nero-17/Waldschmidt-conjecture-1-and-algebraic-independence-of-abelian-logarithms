import Q484.CrystalFull.JetManyEmbedded
import Q484.CrystalFull.JetTransportRadius

namespace Q484.CrystalFull
open MvPowerSeries Matrix Q484.Smooth
variable {σ ι κ F K : Type*} [Field F] [CharZero F] [NormedField K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K]

theorem jetManyEmbedded_tail (φ : F →+* K) {ρ δ : ℝ} (hr : 0 < ρ)
    (hd : 0 < δ) (hd' : δ ≤ 1) (w : κ → F)
    (D : Derivation F (MvPolynomial (JetManyCoordinates ι κ) F)
      (MvPolynomial (JetManyCoordinates ι κ) F))
    (P : MvPolynomial (JetManyCoordinates ι κ) F)
    (g : JetManyCoordinates ι κ → MvPowerSeries (Option σ) K)
    (hX : g (.inr none) = X none)
    (hw : ∀ s, jetCenter (g (.inr (some s))) = C (φ (w s)))
    (flow : ∀ i, pderiv none (g i) = jetEval φ g (D (MvPolynomial.X i)))
    {M A : ℝ} (ha : 1 ≤ A) (hp : ∀ i, ‖φ (P.coeff i)‖ ≤ M)
    (hg : ∀ i, (mixedJetRadius ρ δ hr hd).Bound (g i) A)
    (u : F) (hu : ‖φ u‖ < ρ) (J H : ℕ)
    (d : σ →₀ ℕ) (hj : (d.mapDomain some).degree ≤ J) :
    ‖coeff d (MvPolynomial.eval₂ C (jetEndpoint (φ u) ∘ g) (MvPolynomial.map φ P)) -
      coeff (d.mapDomain some) (MvPolynomial.aeval (g ∘ Sum.inl)
        (MvPolynomial.map φ (MvPolynomial.aeval (jetManyVars w) (transportPolynomial D P u H))))‖ ≤
      M * A^P.totalDegree / δ^J * (‖φ u‖ / ρ)^(H+1) := by
  have h : (d.mapDomain some) none = 0 := by
    have e := congrArg (fun q : Option σ →₀ ℕ => q none) (jetSlice_index d 0)
    simpa using e.symm
  have hmp : ∀ i, ‖(MvPolynomial.map φ P).coeff i‖ ≤ M :=
    fun i => by rw [MvPolynomial.coeff_map]; exact hp _
  have hm : (MvPolynomial.map φ P).totalDegree ≤ P.totalDegree := by
    unfold MvPolynomial.totalDegree
    apply Finset.sup_mono
    intro m hm
    rw [MvPolynomial.mem_support_iff,MvPolynomial.coeff_map] at hm
    exact MvPolynomial.mem_support_iff.mpr fun he => hm (by rw [he,map_zero])
  rw [jetManyEmbedded_coeff φ w D P g hX hw flow u H _ h,
    ← jetEndpoint_eval hr hd (φ u) hu g (MvPolynomial.map φ P) ha hmp hg]
  refine (jetPolynomialTail hr hd hd' (MvPolynomial.map φ P) g ha hmp hg
    (φ u) hu J H _ h hj).trans ?_
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha hm)
      ((norm_nonneg _).trans (hp 0))) (by positivity)) (by positivity)


theorem jetManyTransport_rename (φ : F →+* K)
    (g : JetManyCoordinates ι κ → MvPowerSeries σ K)
    (P : MvPolynomial (ι × Fin 3) F) :
    MvPolynomial.eval₂ C g (MvPolynomial.map φ
      (MvPolynomial.rename (Sum.inl : ι × Fin 3 → JetManyCoordinates ι κ) P)) =
      MvPolynomial.aeval (g ∘ Sum.inl) (MvPolynomial.map φ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp; rfl
  | add p q hp hq => simp only [map_add,MvPolynomial.eval₂_add,hp,hq]
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.eval₂_mul,hp,MvPolynomial.rename_X,MvPolynomial.map_X,
      MvPolynomial.eval₂_X,MvPolynomial.aeval_X,Function.comp_apply]

theorem jetManyTransport_tail (φ : F →+* K) {ρ δ : ℝ} (hr : 0 < ρ)
    (hd : 0 < δ) (hd' : δ ≤ 1) (w : κ → F)
    (D : Derivation F (MvPolynomial (JetManyCoordinates ι κ) F)
      (MvPolynomial (JetManyCoordinates ι κ) F))
    (f : MvPolynomial (ι × Fin 3) F)
    (P : MvPolynomial (JetManyCoordinates ι κ) F) (eqP : P = MvPolynomial.rename (Sum.inl : ι × Fin 3 → JetManyCoordinates ι κ) f)
    (g : JetManyCoordinates ι κ → MvPowerSeries (Option σ) K)
    (hX : g (.inr none) = X none)
    (hw : ∀ s, jetCenter (g (.inr (some s))) = C (φ (w s)))
    (flow : ∀ i, pderiv none (g i) = jetEval φ g (D (MvPolynomial.X i)))
    {M A : ℝ} (ha : 1 ≤ A) (hp : ∀ i, ‖φ (P.coeff i)‖ ≤ M)
    (hg : ∀ i, (mixedJetRadius ρ δ hr hd).Bound (g i) A)
    (u : F) (hu : ‖φ u‖ < ρ) (J H : ℕ)
    (d : σ →₀ ℕ) (hj : (d.mapDomain some).degree ≤ J)
    (T S : ι × Fin 3 → MvPowerSeries σ K)
    (hT : ∀ i, jetCenter (g (.inl i)) = T i)
    (hS : ∀ i, jetEndpoint (φ u) (g (.inl i)) = S i) :
    ‖coeff d (MvPolynomial.aeval S (MvPolynomial.map φ f)) -
      coeff d (MvPolynomial.aeval T (MvPolynomial.map φ (MvPolynomial.aeval (jetManyVars w) (transportPolynomial D P u H))))‖ ≤
      M * A^P.totalDegree / δ^J * (‖φ u‖ / ρ)^(H+1) := by
  have h := jetManyEmbedded_tail φ hr hd hd' w D P g hX hw flow ha hp hg u hu J H d hj
  have he : (jetEndpoint (φ u) ∘ g) ∘ Sum.inl = S := funext hS
  have ht : jetCenter ∘ (g ∘ Sum.inl) = T := funext hT
  rw [← jetCenter_coeff,jetCenter_eval,ht] at h
  subst P
  rw [jetManyTransport_rename,he] at h
  exact h


theorem jetManyTransport_frame (φ : F →+* K) {ρ δ : ℝ} (hr : 0 < ρ)
    (hd : 0 < δ) (hd' : δ ≤ 1) (w : κ → F)
    (D : Derivation F (MvPolynomial (JetManyCoordinates ι κ) F)
      (MvPolynomial (JetManyCoordinates ι κ) F))
    (f : MvPolynomial (ι × Fin 3) F)
    (g : JetManyCoordinates ι κ → MvPowerSeries (Option σ) K)
    (hX : g (.inr none) = X none)
    (hw : ∀ s, jetCenter (g (.inr (some s))) = C (φ (w s)))
    (flow : ∀ i, pderiv none (g i) = jetEval φ g (D (MvPolynomial.X i)))
    {M A : ℝ} (ha : 1 ≤ A) (hp : ∀ i, ‖φ (f.coeff i)‖ ≤ M)
    (hg : ∀ i, (mixedJetRadius ρ δ hr hd).Bound (g i) A)
    (u : F) (hu : ‖φ u‖ < ρ) (J H : ℕ)
    (d : σ →₀ ℕ) (hj : (d.mapDomain some).degree ≤ J)
    (T S : ι × Fin 3 → MvPowerSeries σ K)
    (a : ι → JetFrameData σ K (φ u))
    (along : ∀ i, jetFrameAlong (a i) (fun j => g (.inl (i,j))))
    (ht : ∀ i, jetInvariantAt (fun j => T (i,j)) (PowerSeries.constantCoeff (a i).c.val)
      (fun j => (a i).B *ᵥ (a i).ξ j))
    (hs : ∀ i, jetInvariantAt (fun j => S (i,j)) (jetAt (φ u) (a i).c) (a i).ξ)
    (t : ∀ i, PowerSeries.constantCoeff (jetZeroRestriction (g (.inl i))) = constantCoeff (T i))
    (s : ∀ i, (∑' n, PowerSeries.coeff n (jetZeroRestriction (g (.inl i))) * (φ u)^n) =
      constantCoeff (S i)) :
    ‖coeff d (MvPolynomial.aeval S (MvPolynomial.map φ f)) -
      coeff d (MvPolynomial.aeval T (MvPolynomial.map φ (MvPolynomial.aeval (jetManyVars w) (transportPolynomial D (MvPolynomial.rename Sum.inl f) u H))))‖ ≤
      M * A^f.totalDegree / δ^J * (‖φ u‖ / ρ)^(H+1) := by
  have values (i : ι) := jetFrameData_values hr hd hu (a i) (fun j => g (.inl (i,j)))
    (fun j => T (i,j)) (fun j => S (i,j)) (fun j => hg (.inl (i,j))) (along i)
    (ht i) (hs i) (fun j => t (i,j)) (fun j => s (i,j))
  have hm := (norm_nonneg _).trans (hp 0)
  have hcoeff : ∀ i, ‖φ ((MvPolynomial.rename (Sum.inl : ι × Fin 3 → JetManyCoordinates ι κ)
      f).coeff i)‖ ≤ M := by
    intro i
    by_cases h : (MvPolynomial.rename (Sum.inl : ι × Fin 3 → JetManyCoordinates ι κ)
      f).coeff i = 0
    · rw [h,map_zero,norm_zero]
      exact hm
    obtain ⟨b,rfl,_⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ h
    rw [MvPolynomial.coeff_rename_mapDomain _ Sum.inl_injective]
    exact hp b
  refine (jetManyTransport_tail φ hr hd hd' w D f _ rfl g hX hw flow ha hcoeff hg u hu
    J H d hj T S (fun i => (values i.1).1 i.2) (fun i => (values i.1).2 i.2)).trans ?_
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (MvPolynomial.totalDegree_rename_le _ _))
      hm) (by positivity)) (by positivity)


theorem jetManyTransport_uniform (φ : F →+* K) {ρ δ : ℝ} (hr : 0 < ρ)
    (hd : 0 < δ) (hd' : δ ≤ 1) (w : κ → F)
    (D : Derivation F (MvPolynomial (JetManyCoordinates ι κ) F)
      (MvPolynomial (JetManyCoordinates ι κ) F))
    {A p : ℝ} (ha : 1 ≤ A) (hp : 1 < p) :
    ∃ E : ℕ, ∀ (g : JetManyCoordinates ι κ → MvPowerSeries (Option σ) K)
    (hX : g (.inr none) = X none)
    (hw : ∀ s, jetCenter (g (.inr (some s))) = C (φ (w s)))
    (flow : ∀ i, pderiv none (g i) = jetEval φ g (D (MvPolynomial.X i)))
    (hg : ∀ i, (mixedJetRadius ρ δ hr hd).Bound (g i) A)
    (u : F) (hu : ‖φ u‖ < ρ) (J H : ℕ)
    (d : σ →₀ ℕ) (_hj : d.degree < J) (f : MvPolynomial (ι × Fin 3) F)
    (T S : ι × Fin 3 → MvPowerSeries σ K)
    (a : ι → JetFrameData σ K (φ u))
    (along : ∀ i, jetFrameAlong (a i) (fun j => g (.inl (i,j))))
    (ht : ∀ i, jetInvariantAt (fun j => T (i,j)) (PowerSeries.constantCoeff (a i).c.val)
      (fun j => (a i).B *ᵥ (a i).ξ j))
    (hs : ∀ i, jetInvariantAt (fun j => S (i,j)) (jetAt (φ u) (a i).c) (a i).ξ)
    (t : ∀ i, PowerSeries.constantCoeff (jetZeroRestriction (g (.inl i))) = constantCoeff (T i))
    (s : ∀ i, (∑' n, PowerSeries.coeff n (jetZeroRestriction (g (.inl i))) * (φ u)^n) =
      constantCoeff (S i)),
    ‖coeff d (MvPolynomial.aeval S (MvPolynomial.map φ f)) -
      coeff d (MvPolynomial.aeval T (MvPolynomial.map φ (MvPolynomial.aeval (jetManyVars w) (transportPolynomial D (MvPolynomial.rename Sum.inl f) u H))))‖ ≤
      jetGaussNorm φ f * p^(E*(f.totalDegree+J+1)) * (‖φ u‖ / ρ)^(H+1) := by
  obtain ⟨E,hE⟩ := jetTransport_constant ha hd hp
  refine ⟨E,?_⟩
  intro g hX hw flow hg u hu J H d hj f T S a along ht hs t s
  have hj' : (d.mapDomain some).degree ≤ J := by rw [jetOrder_some]; exact hj.le
  refine (jetManyTransport_frame φ hr hd hd' w D f g hX hw flow ha (jetGaussNorm_coeff φ f)
    hg u hu J H d hj' T S a along ht hs t s).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hE _ _)
    ((norm_nonneg _).trans (jetGaussNorm_coeff φ f 0))) (by positivity)


variable [Fintype σ]

theorem jetManyTransport_radius (φ : F →+* K) {ρ : ℝ} (hr : 0 < ρ)
    (w : κ → F)
    (D : Derivation F (MvPolynomial (JetManyCoordinates ι κ) F)
      (MvPolynomial (JetManyCoordinates ι κ) F))
    {A p : ℝ} (ha : 1 ≤ A) (hp : 1 < p) :
    ∃ E : ℕ, ∀ (g : JetManyCoordinates ι κ → MvPowerSeries (Option σ) K)
    (hX : g (.inr none) = X none)
    (hw : ∀ s, jetCenter (g (.inr (some s))) = C (φ (w s)))
    (flow : ∀ i, pderiv none (g i) = jetEval φ g (D (MvPolynomial.X i)))
    (u : F) (hu : ‖φ u‖ < ρ) (J H : ℕ)
    (d : σ →₀ ℕ) (_hj : d.degree < J) (f : MvPolynomial (ι × Fin 3) F)
    (T S : ι × Fin 3 → MvPowerSeries σ K)
    (a : ι → JetFrameData σ K (φ u))
    (along : ∀ i, jetFrameAlong (a i) (fun j => g (.inl (i,j))))
    (base : ∀ i, ∃ w : PowerSeries K, g (.inr i) = jetULift w ∧ JetSeriesBound ρ A w)
    (zero : ∀ ij, JetSeriesBound ρ A (jetZeroRestriction (g (.inl ij))))
    (c : ∀ i, JetSeriesBound ρ A (a i).c.val)
    (dirs : ∀ i j k, JetSeriesBound ρ A
      (jetMovingColumn (a i).L ((a i).B *ᵥ (a i).ξ j) k))
    (ht : ∀ i, jetInvariantAt (fun j => T (i,j)) (PowerSeries.constantCoeff (a i).c.val)
      (fun j => (a i).B *ᵥ (a i).ξ j))
    (hs : ∀ i, jetInvariantAt (fun j => S (i,j)) (jetAt (φ u) (a i).c) (a i).ξ)
    (t : ∀ i, PowerSeries.constantCoeff (jetZeroRestriction (g (.inl i))) = constantCoeff (T i))
    (s : ∀ i, (∑' n, PowerSeries.coeff n (jetZeroRestriction (g (.inl i))) * (φ u)^n) =
      constantCoeff (S i)),
    ‖coeff d (MvPolynomial.aeval S (MvPolynomial.map φ f)) -
      coeff d (MvPolynomial.aeval T (MvPolynomial.map φ (MvPolynomial.aeval (jetManyVars w) (transportPolynomial D (MvPolynomial.rename Sum.inl f) u H))))‖ ≤
      jetGaussNorm φ f * p^(E*(f.totalDegree+J+1)) * (‖φ u‖ / ρ)^(H+1) := by
  obtain ⟨δ,hd,hd',bound⟩ := jetInvariant_radius (σ := σ) (K := K) hr ha
  obtain ⟨E,hE⟩ := jetManyTransport_uniform (σ := σ) φ hr hd hd' w D ha hp
  refine ⟨E,?_⟩
  intro g hX hw flow u hu J H d hj f T S a along base zero c dirs ht hs t s
  refine hE g hX hw flow ?_ u hu J H d hj f T S a along ht hs t s
  rintro (⟨i,k⟩ | i)
  · obtain ⟨hx,hy,hb⟩ := bound (g (.inl (i,0))) (g (.inl (i,1))) (g (.inl (i,2)))
      (a i).c.val (fun j => jetMovingColumn (a i).L ((a i).B *ᵥ (a i).ξ j) 0)
      (fun j => jetMovingColumn (a i).L ((a i).B *ᵥ (a i).ξ j) 1)
      (zero (i,0)) (zero (i,1)) (zero (i,2)) (c i)
      (fun j => dirs i j 0) (fun j => dirs i j 1)
      (along i).1 (along i).2.1 (along i).2.2
    fin_cases k
    · exact hx
    · exact hy
    · exact hb
  · obtain ⟨w,he,hw'⟩ := base i
    rw [he]
    exact jetULift_bound hr hd w hw'

end Q484.CrystalFull


