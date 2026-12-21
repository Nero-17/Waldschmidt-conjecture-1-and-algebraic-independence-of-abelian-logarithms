import Q484.CrystalFull.JetHeightManyBounds

namespace Q484.CrystalFull
open MvPolynomial Q484.Smooth
variable {ι σ F : Type*} [Field F] [CharZero F]

theorem jetMany_clear (A : Subring F) (w : σ → F)
    (D : Derivation F (MvPolynomial (JetManyCoordinates ι σ) F)
      (MvPolynomial (JetManyCoordinates ι σ) F))
    (u b : F) (d r : ℕ) (hr : ∀ s, (r : F) * w s ∈ A)
    (h : ∀ i, C ((d : F)*u) * D (X i) ∈ jetIntegral _ A)
    (P : MvPolynomial (JetManyCoordinates ι σ) F) (hp : C b * P ∈ jetIntegral _ A)
    (H k : ℕ) (hk : ∀ i, (D (X i)).totalDegree ≤ 1+k) :
    C ((r : F)^(P.totalDegree + H*k) * ((H.factorial : F)*d^H*b)) *
      aeval (jetManyVars w) (transportPolynomial D P u H) ∈ jetIntegral _ A := by
  have hv (i : JetManyCoordinates ι σ) :
      C (r : F) * jetManyVars w i ∈ jetIntegral _ A := by
    rcases i with i | j
    · exact (jetIntegral _ A).mul_mem (jetIntegral_C A (jet_nat_mem A r)) (jetIntegral_X A i)
    cases j
    · simp [jetManyVars]
    · rw [jetManyVars, ← map_mul]
      exact jetIntegral_C A (hr _)
  have hc := transportPolynomial_clear A D u b d h P hp H
  have hd := (totalDegree_mul (C ((H.factorial : F)*d^H*b)) (transportPolynomial D P u H)).trans
    (Nat.add_le_add (totalDegree_C _).le (transportPolynomial_degree D hk P u H))
  rw [zero_add] at hd
  have ha := jetIntegral_aeval A (r : F) (jet_nat_mem A r) _ hv _ hc _ hd
  rw [map_mul, aeval_C] at ha
  rw [map_mul C, mul_assoc]
  exact ha

set_option maxHeartbeats 1100000 in
theorem jetManyTransport_extension {ι σ : Type*} [Fintype ι] [Fintype σ] (c : ι → σ)
    {F : Type*} [Field F] [NumberField F] (A B : σ → Polynomial F) (u : F) :
    ∃ d r k : ℕ, ∃ L W : ℝ, 1 ≤ W ∧ 0 < d ∧ 0 < r ∧ 0 ≤ L ∧
      ∀ (K : Type*) [Field K] [CharZero K] (j : F →+* K)
      (f : MvPolynomial (ι × Fin 3) K) (b : ℕ), 0 < b →
      C (b : K) * f ∈ jetIntegral _ (integralClosure ℤ K).toSubring →
      ∀ H : ℕ,
      let N := f.totalDegree + H*k
      let den := r^N * (H.factorial*d^H*b)
      let Q := jetManyTransport c (fun s => (A s).map j) (fun s => (B s).map j) f (j u) H
      0 < den ∧ Q.totalDegree ≤ N ∧
        C (den : K) * Q ∈ jetIntegral _ (integralClosure ℤ K).toSubring ∧
        ∀ φ : K →+* ℂ, simplexMass (MvPolynomial.map φ Q) ≤
          (((H : ℝ)+1) * (max 1 (‖(φ.comp j) u‖ *
            ((Fintype.card (JetManyCoordinates ι σ) : ℝ)*L*(N : ℝ))))^H *
            simplexMass (MvPolynomial.map φ f)) *
            W ^ N := by
  let w := fun s => ((A s^3-27*B s^2).eval 0)⁻¹
  obtain ⟨r,hr,hw⟩ := jetField_clear w
  obtain ⟨d,hd,h⟩ := jetField_polys (fun i => jetManyField c A B (X i)) u
  obtain ⟨T,hT⟩ := (Set.finite_range (fun t : (F →+* ℂ) × σ => ‖t.1 (w t.2)‖)).bddAbove
  obtain ⟨k,L,hL,hk,hD⟩ := jetField_generator_bounds (jetManyField c A B)
  refine ⟨d,r,k,L,max 1 T,le_max_left _ _,hd,hr,hL,?_⟩
  intro K _ _ j f b hb hf H
  have eval0 (p : Polynomial F) : (p.map j).eval 0 = j (p.eval 0) := by
    rw [← map_zero j,Polynomial.eval_map_apply]
  have ev (s : σ) : (((A s).map j)^3-27*((B s).map j)^2).eval 0 = j ((A s^3-27*B s^2).eval 0) := by
    rw [← eval0]
    simp [Polynomial.map_ofNat]
  have hw' (s : σ) : (r:K) * ((((A s).map j)^3-27*((B s).map j)^2).eval 0)⁻¹ ∈
      (integralClosure ℤ K).toSubring := by
    rw [ev,← map_inv₀,← map_natCast j,← map_mul]
    exact IsIntegral.map j.toIntAlgHom (show IsIntegral ℤ _ from hw s)
  have hi (i : JetManyCoordinates ι σ) : C ((d:K)*j u) *
      jetManyField c (fun s => (A s).map j) (fun s => (B s).map j) (X i) ∈
      jetIntegral _ (integralClosure ℤ K).toSubring := by
    have t := jetIntegral_map j (h i)
    rw [map_mul,map_C,map_mul,map_natCast,jetManyField_map_X] at t
    exact t
  have hk' (i : JetManyCoordinates ι σ) :
      (jetManyField c (fun s => (A s).map j) (fun s => (B s).map j) (X i)).totalDegree ≤ 1+k := by
    rw [← jetManyField_map_X]
    unfold totalDegree
    rw [support_map_of_injective _ j.injective]
    exact hk i
  let D := jetManyField c (fun s => (A s).map j) (fun s => (B s).map j)
  let z := fun s => ((((A s).map j)^3-27*((B s).map j)^2).eval 0)⁻¹
  let P := rename (Sum.inl : ι × Fin 3 → JetManyCoordinates ι σ) f
  have deg := transportPolynomial_degree D hk' P (j u) H
  have he : P.totalDegree = f.totalDegree := jetManyRename_degree σ f
  rw [he] at deg
  refine ⟨by positivity,(jetMany_degree z _).trans deg,?_,?_⟩
  · have hi' := jetMany_clear (integralClosure ℤ K).toSubring z D (j u) (b:K) d r hw' hi P
      (jetManyRename_integral σ _ _ _ hf) H k hk'
    rw [he] at hi'
    simp only [Nat.cast_mul,Nat.cast_pow]
    exact hi'
  · intro φ
    have ht := transportPolynomial_arch_bound D φ P (j u) H k hL hk' (fun i => by
      unfold D
      rw [← jetManyField_map_X,MvPolynomial.map_map]
      exact hD (φ.comp j) i)
    have hz (s : σ) : ‖φ (z s)‖ ≤ max 1 T := by
      unfold z
      rw [ev,← map_inv₀ j]
      exact (hT (Set.mem_range_self (φ.comp j,s))).trans (le_max_right _ _)
    rw [he,show simplexMass (MvPolynomial.map φ P) = simplexMass (MvPolynomial.map φ f)
      from jetManyRename_mass σ φ f] at ht
    exact (jetMany_arch_bound φ z (le_max_left 1 T) hz _ _ deg).trans
      (mul_le_mul_of_nonneg_right ht (by positivity))

set_option maxHeartbeats 1100000 in
theorem jetManyTransport_extension_family {ι σ : Type*} [Fintype ι] [Fintype σ] (c : ι → σ)
    {F : Type*} [Field F] [NumberField F] (A B : σ → Polynomial F) (u : F) :
    ∃ d r k : ℕ, ∃ R : ℝ, 0 < d ∧ 0 < r ∧ 0 ≤ R ∧
      ∀ (D H b : ℕ), 0 < b →
      let N := D + H*k
      let den := r^N * (H.factorial*d^H*b)
      let cost := (H:ℝ) * Real.log ((H:ℝ)+2) + R * ((D:ℝ)+H)
      0 < den ∧ Real.log den ≤ Real.log b + cost ∧
      ∀ (K : Type*) [Field K] [CharZero K] (j : F →+* K)
        (f : MvPolynomial (ι × Fin 3) K), f.totalDegree ≤ D →
        C (b : K) * f ∈ jetIntegral _ (integralClosure ℤ K).toSubring →
        let Q := jetManyTransport c (fun s => (A s).map j) (fun s => (B s).map j) f (j u) H
        Q.totalDegree ≤ N ∧ C (den : K) * Q ∈ jetIntegral _ (integralClosure ℤ K).toSubring ∧
        ∀ φ : K →+* ℂ, Real.log (max 1 (simplexMass (MvPolynomial.map φ Q))) ≤
          Real.log (max 1 (simplexMass (MvPolynomial.map φ f))) + cost := by
  obtain ⟨d,r,k,L,W,hW,hd,hr,hL,h⟩ := jetManyTransport_extension c A B u
  let costU := fun φ : F →+* ℂ => ‖φ u‖ * ((Fintype.card (JetManyCoordinates ι σ) : ℝ)*L)

  obtain ⟨T,hT⟩ := (Set.finite_range (fun φ => 1+costU φ+Real.log W)).bddAbove
  let R := max 0 (max T (Real.log r + Real.log d))
  have hR : 0 ≤ R := le_max_left _ _
  refine ⟨d,r,k,R*((k:ℝ)+1),hd,hr,by positivity,?_⟩
  intro D H b hb
  refine ⟨by positivity,?_,?_⟩
  · rw [← add_assoc]
    exact (jetHeight_log_den d r b _ H hd hr hb).trans
      (add_le_add le_rfl (jetHeight_linear D H k hR
        ((le_max_right _ _).trans (le_max_right _ _))))
  · intro K _ _ j f hf hi
    obtain ⟨_,hdeg,hint,hm⟩ := h K j f b hb hi H
    have hN := Nat.add_le_add_right hf (H*k)
    refine ⟨hdeg.trans hN,jetHeight_enlarge _ _ r _ _ _ hN hint,?_⟩
    intro φ
    have hc : 0 ≤ costU (φ.comp j) := by unfold costU; positivity
    have hw := hW
    have he := hm φ
    rw [← mul_assoc ‖(φ.comp j) u‖] at he
    have ht : 1+costU (φ.comp j)+Real.log W ≤ R :=
      (hT (Set.mem_range_self (φ.comp j))).trans ((le_max_left _ _).trans (le_max_right _ _))
    rw [← add_assoc]
    exact (jetHeight_log_arch H (f.totalDegree+H*k) hc hw he).trans
      (add_le_add le_rfl ((jetHeight_linear f.totalDegree H k hR ht).trans
        (mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_le.mpr hf) le_rfl) (by positivity))))

end Q484.CrystalFull
