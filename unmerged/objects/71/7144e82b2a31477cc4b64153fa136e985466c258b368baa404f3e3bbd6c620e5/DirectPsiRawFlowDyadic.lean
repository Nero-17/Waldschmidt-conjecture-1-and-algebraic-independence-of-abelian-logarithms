import Q484.SignedFull.DirectPsiRawFlowRecv
import Q484.SignedFull.DirectPsiRawDyadicSample
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Local Q484.Smooth Q484.AddChange Q484.Mixed NumberField IsDedekindDomain Q484.Division
open scoped NumberField Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
open Q484.Crystal Q484.Height Finset Q484.Readout Q484.Scales Filter
variable {I : Type} [LinearOrder I] [Fintype I] {d : ℕ}
    {Base : Type} [Field Base] [NumberField Base]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]

private theorem psiRawFlow_one {K R F : Type} [Field K] [CommRing R] [Algebra K R] [Field F]
    (D : Fin d → Derivation K R R) (ev : R →+* F) :
    algebraicJet (fun i => D i) ev (1:R) =
      fun k => if k = 0 then 1 else 0 := by
  have hz (m : ℕ) (u : Fin m → Fin d) : wordDeriv (fun i => D i) u 0 = 0 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [wordDeriv, map_zero, ih]
  funext k
  by_cases hk : k = 0
  · subst k
    rw [if_pos rfl]
    unfold algebraicJet
    have hz : (∑ i, (0 : Fin d → ℕ) i) = 0 := by simp
    rw [hz]
    have he (u : Fin 0 → Fin d) : wordIndex ⟨0,u⟩ = 0 := by
      funext i
      simp [wordIndex]
    simp [wordCoefficient, wordDeriv, he]
  rw [if_neg hk]
  unfold algebraicJet wordCoefficient
  refine Finset.sum_eq_zero fun u _ => ?_
  split
  · have hpos : (∑ i, k i) ≠ 0 := by
      intro h
      apply hk
      funext i
      exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := k)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq h)
    have h (m : ℕ) (hm : m ≠ 0) (w : Fin m → Fin d) :
        wordDeriv (fun i => D i) w (1:R) = 0 := by
      cases m with
      | zero => exact (hm rfl).elim
      | succ m => rw [wordDeriv, show D (w 0) 1 = 0 by simp, hz]
    simp only [h _ hpos u, map_zero, zero_div]
  · rfl

theorem psiRawFlowDyadic (V₀ : Type) [Fintype V₀] {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    (e : Fin d ≃ Col I (PairIndex I)) (eF b a : ℕ) (BF : ℝ) {r : ℕ} (hr : 1 ≤ r)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (extra : ℕ := 0) :
    ∃ c : ℕ, Fintype.card (I ⊕ (Bool × Fin 2)) + extra ≤ c ∧ ∀ᶠ i in atTop,
    let m := seq i
    let N := m^(2*r)
    let R := smoothR m
    let Y := (m:ℝ)*R^(b+a+200)
    let q₁ := ⌊(N:ℝ)^ε⌋₊
    ∀ [NeZero N] {F : Type} [Field F] [NumberField F] [Algebra Base F] [IsScalarTower ℚ Base F]
      (_hfield : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ BF*(m:ℝ)^eF)
      {S V K T : Type} [Fintype S] [Fintype V] [Field K] [CommRing T] [Algebra K T] [Algebra K F],
    let recv := receivingPlaces F place
    ∀ (J : ℕ) (p : S → MvPolynomial V₀ F) (axis : V₀ → Option V)
    (x : V → T) (der : Fin d → Derivation K T T)
    (W : Fin d → V → MvPolynomial V K) (hw : ∀ i j, MvPolynomial.aeval x (W i j) = der i (x j))
    (ev : (Fin d → ZMod N) → T →+* F) (he : ∀ y z, ev y (algebraMap K T z) = algebraMap K F z)
    (w : ℕ) (hwdeg : ∀ i j, (W i j).totalDegree ≤ w)
    (M G U C : ℝ) (hG : 0 ≤ G) (hU : 0 ≤ U) (hC : 0 ≤ C)
    (bad : FinitePlace F → Finset (Fin d → ZMod N)) (bad' : InfinitePlace F → Finset (Fin d → ZMod N))
    (D : (Fin d → ZMod N) → Ideal (𝓞 F)) (L Z : Ideal (𝓞 F))
    (hD : ∀ y, D y ≠ ⊥) (hL : L ≠ ⊥) (hZ : Z ≠ ⊥)
    (hclear : ∀ y j, IdealClears (D y) (ev y (x j)))
    (hW : ∀ i j m, IdealClears Z (algebraMap K F ((W i j).coeff m)))
    (hord : ∀ v ∉ receivingPlaces F place, ∀ y, y ∉ bad v →
      emultiplicity v.maximalIdeal.asIdeal (D y) ≤ emultiplicity v.maximalIdeal.asIdeal L)
    (bits E : ℕ) (G₀ : ℝ) (A : (Fin d → ZMod N) → InfinitePlace F → ℝ) (A' : InfinitePlace F → ℝ)
    (ρ : F →+* ℂ) (ii : F) (hii : ρ ii = Complex.I)
    (hdyadic : ∀ u j, ∃ x y : ℤ, (2:F)^bits * (p u).coeff j = (x:F)+(y:F)*ii)
    (hG₀ : 0 ≤ G₀) (hcoeff : ∀ (ψ : F →+* ℂ) u j, ‖ψ ((p u).coeff j)‖ ≤ Real.exp G₀)
    (hE : (E:ℝ) ≤ (m:ℝ)*R^(b+7)) (hJ : (J:ℝ) ≤ (m:ℝ)*R^(b+7))
    (hsize : G₀+bits*Real.log 2 ≤ (m:ℝ)*R^(b+7))
    (hdeg : ∀ u, (p u).totalDegree ≤ E)
    (hrec : ∀ (v : ↥(receivingPlaces F place)) y, y ∉ bad v.val →
      let σ := algebraMap F (receiveField F q place ((receivingIndex F place).symm v))
      (∀ i j m, ‖σ (algebraMap K F ((W i j).coeff m))‖ ≤ Real.exp G) ∧
      (∀ j, ‖σ (ev y (x j))‖ ≤ Real.exp U))
    (hk : U ≤ M) (hiδ : G + w*U + Real.log q ≤ M)
    (hm : M ≤ R^a)
    (hA : ∀ y v, 0 ≤ A y v) (hA' : ∀ v, 0 ≤ A' v)
    (hfieldMass : ∀ (v : InfinitePlace F) i j,
      simplexMass (MvPolynomial.map (v.embedding.comp (algebraMap K F)) (W i j)) ≤ C)
    (hall : ∀ (v : InfinitePlace F) y j, ‖v.embedding (ev y (x j))‖ ≤ Real.exp (A y v))
    (hgood : ∀ (v : InfinitePlace F) y, y ∉ bad' v → ∀ j, ‖v.embedding (ev y (x j))‖ ≤ Real.exp (A' v))
    (hd : ∀ y, normalizedLogNorm Z + ((w:ℝ)+1)*normalizedLogNorm (D y) ≤ R^a)
    (hl₀ : normalizedLogNorm Z + ((w:ℝ)+1)*normalizedLogNorm L ≤ R^a)
    (hrange : ∀ y, coefficientCost ∅ (fun _ => 0) (A y) +
      coefficientCost ∅ (fun _ => 0) (fun v => psiRawSlope d (Fintype.card V) w C (A y v)) +
      ((d:ℝ)+1)*Real.log 2 ≤ R^a)
    (hwide : ∀ v, A' v+psiRawSlope d (Fintype.card V) w C (A' v)+
      ((d:ℝ)+1)*Real.log 2 ≤ R^a)
    (ha : ∀ w x, (univ.filter fun a : (I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N) => x + orbitShiftRow e a ∈ bad' w).card * q₁ ≤
      Fintype.card ((I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N)))
    (hb : ∀ w ∈ recv, ∀ x, (univ.filter fun a : (I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N) => x + orbitShiftRow e a ∈ bad w).card * q₁ ≤
      Fintype.card ((I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N)))
    (loci : FinitePlace F → (Fin d → ZMod N) → (I ⊕ (Bool × Fin 2)) → Finset (ZMod N × ZMod N))
    (hl : ∀ l ∉ recv, ∀ x, (∑ j, (loci l x j).card) ≤ c)
    (ho : ∀ l ∉ recv, ∀ x y, y (e.symm .scalar) = 0 → (∀ j, y (e.symm (.center j)) = 0) →
      x+y ∈ bad l → ∃ j, orbitShiftPair e j (x+y) ∈ loci l x j),
    jetRowCosts q place J (fun u y k (_ : Unit) => letterCoeff (p u) (fun j => algebraicJet (fun l => der l) (ev y) ((axis j).elim 1 x)) k)
      R c (Y*R^70) (Y*R^70) (Y*R^70) := by

  obtain ⟨c,hc,hev⟩ := psiRawDyadicSample q place V₀ scale e eF b a BF hr hε hε' extra
  refine ⟨c,hc,?_⟩
  filter_upwards [hev] with i hi
  intro m N R Y q₁ _ F _ _ _ _ hfield S V K T _ _ _ _ _ _ recv J p axis x der W hw ev he w hwdeg
    M G U C hG hU hC bad bad' D L Z hD hL hZ hclear hW hord bits E G₀ A A' ρ ii hii hdyadic hG₀ hcoeff hE hJ hsize hdeg hrec
    hk hiδ hm hA hA' hfieldMass hall hgood hd hl₀ hrange hwide ha hb loci hl ho
  have hq := Real.log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast (Fact.out : q.Prime).one_le)
  refine hi (F:=F) hfield J p (fun y j => algebraicJet (fun l => der l) (ev y) ((axis j).elim 1 x))
    M bad bad' (fun y => D y*((D y)^w*Z)) (L*(L^w*Z))
    (fun y => (psiRawFlow_commonPrice w (hD y) hZ).1) (psiRawFlow_commonPrice w hL hZ).1
    ?_
    (fun v hv y hy => psiRawFlow_commonOrd v _ _ _ w (hord v hv y hy))
    bits E (Real.exp (-(G+w*U+Real.log q))) (Real.exp U) G₀ A
    (fun y v => psiRawSlope d (Fintype.card V) w C (A y v)) A'
    (fun v => psiRawSlope d (Fintype.card V) w C (A' v))
    (Real.exp_pos _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    (Real.one_le_exp_iff.mpr hU) ρ ii hii hdyadic hG₀ hcoeff hE hJ hsize hdeg ?_ (Real.exp_le_exp.mpr hk) ?_ hm hA
    (fun y v => psiRawSlope_nonneg _ _ _ hC (hA y v)) hA'
    (fun v => psiRawSlope_nonneg _ _ _ hC (hA' v)) ?_ ?_
    ?_ ?_ hrange hwide ha hb loci hl ho
  · intro y j
    cases h : axis j with
    | some t =>
      exact psiRawFlow_jetClear x der W hw (ev y) (he y) hwdeg hW (hclear y) t
    | none =>
      intro k _ z _
      simp only [Option.elim,psiRawFlow_one]
      split
      · exact ⟨z,mul_one _⟩
      · exact ⟨0,by simp⟩
  · intro v y hy j k
    cases h : axis j with
    | some t =>
      exact psiRawFlow_recv q (algebraMap F (receiveField F q place ((receivingIndex F place).symm v))) x der W hw (ev y) (he y) hwdeg hG hU
        (hrec v y hy).1 (hrec v y hy).2 t k
    | none =>
      simp only [Option.elim,psiRawFlow_one]
      split
      · subst k
        simpa using Real.one_le_exp_iff.mpr hU
      · simpa using (Real.exp_pos U).le
  · rw [Real.exp_neg, one_div, inv_inv]
    exact Real.exp_le_exp.mpr hiδ
  · intro v y j k _
    cases h : axis j with
    | some t =>
      exact directPsiRawFlow x der W hw (ev y) (he y) v.embedding hC
        (hfieldMass v) hwdeg (hA y v) (hall v y) t k
    | none =>
      simp only [Option.elim,psiRawFlow_one]
      split
      · rw [map_one,norm_one]
        exact Real.one_le_exp_iff.mpr (add_nonneg (hA y v)
          (mul_nonneg (psiRawSlope_nonneg _ _ _ hC (hA y v)) (Nat.cast_nonneg _)))
      · rw [map_zero,norm_zero]
        exact (Real.exp_pos _).le
  · intro v y hy j k _
    cases h : axis j with
    | some t =>
      exact directPsiRawFlow x der W hw (ev y) (he y) v.embedding hC
        (hfieldMass v) hwdeg (hA' v) (hgood v y hy) t k
    | none =>
      simp only [Option.elim,psiRawFlow_one]
      split
      · rw [map_one,norm_one]
        exact Real.one_le_exp_iff.mpr (add_nonneg (hA' v)
          (mul_nonneg (psiRawSlope_nonneg _ _ _ hC (hA' v)) (Nat.cast_nonneg _)))
      · rw [map_zero,norm_zero]
        exact (Real.exp_pos _).le
  · intro y
    rw [(psiRawFlow_commonPrice w (hD y) hZ).2]
    exact hd y
  · rw [(psiRawFlow_commonPrice w hL hZ).2]
    exact hl₀

#print axioms psiRawFlowDyadic
end Q484.Signed.Direct
