import Q484.HeightFull.Rank61SingleFlowRows
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Local Q484.Smooth Q484.AddChange Q484.Mixed NumberField IsDedekindDomain Q484.Division
open scoped NumberField Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
variable {F S V : Type} [Fintype S] [Field F] [NumberField F]
    {N d : ℕ} [NeZero N]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]

open Q484.Crystal Q484.Height Finset
local notation "Rows" => (Fin d → ZMod N)
open Q484.Readout
private theorem rankSingleFlowOne {K R F : Type} [Field K] [CommRing R] [Algebra K R] [Field F]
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

theorem rank61SingleAxisRows {K T V₀ : Type} (axis : V₀ → Option V) [Fintype V] [Field K] [CommRing T]
    [Algebra K T] [Algebra K F] (R Y : ℝ) (c : ℕ)
    (hR : 2 ≤ R) (hy : R^200 ≤ Y) (hf : ballThreshold F / Real.log 2 ≤ Y)
    (J : ℕ) (p : S → MvPolynomial V₀ F)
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
    (bits E : ℕ) (H : ℝ) (A : (Fin d → ZMod N) → InfinitePlace F → ℝ) (A' : InfinitePlace F → ℝ)
    (hpoly : ∀ u m, IdealClears (Ideal.span {((2:𝓞 F)^bits)}) ((p u).coeff m))
    (hdeg : ∀ u, (p u).totalDegree ≤ E)
    (hrec : ∀ (v : ↥(receivingPlaces F place)) y, y ∉ bad v.val →
      let σ := algebraMap F (receiveField F q place ((receivingIndex F place).symm v))
      (∀ i j m, ‖σ (algebraMap K F ((W i j).coeff m))‖ ≤ Real.exp G) ∧
      (∀ j, ‖σ (ev y (x j))‖ ≤ Real.exp U))
    (hk : U ≤ M) (hiδ : G + w*U + Real.log q ≤ M)
    (hm : ((E:ℝ)+J)*M ≤ Y/4)
    (hA : ∀ y v, 0 ≤ A y v) (hA' : ∀ v, 0 ≤ A' v)
    (hmass : ∀ (v : InfinitePlace F) u, simplexMass (MvPolynomial.map v.embedding (p u)) ≤ Real.exp H)
    (hfieldMass : ∀ (v : InfinitePlace F) i j,
      simplexMass (MvPolynomial.map (v.embedding.comp (algebraMap K F)) (W i j)) ≤ C)
    (hall : ∀ (v : InfinitePlace F) y j, ‖v.embedding (ev y (x j))‖ ≤ Real.exp (A y v))
    (hgood : ∀ (v : InfinitePlace F) y, y ∉ bad' v → ∀ j, ‖v.embedding (ev y (x j))‖ ≤ Real.exp (A' v))
    (hH : 0 ≤ H) (hHY : H ≤ Y/16)
    (hbits₀ : (bits:ℝ) ≤ Y/32) (hfac : Real.log (J.factorial:ℝ) ≤ Y/32)
    (hd : ∀ y, ((E:ℝ)+J)*(normalizedLogNorm Z + ((w:ℝ)+1)*normalizedLogNorm (D y)) ≤ Y/16)
    (hl₀ : ((E:ℝ)+J)*(normalizedLogNorm Z + ((w:ℝ)+1)*normalizedLogNorm L) ≤ Y/16)
    (hrange : ∀ y, ((E:ℝ)+J)*(coefficientCost ∅ (fun _ => 0) (A y) +
      coefficientCost ∅ (fun _ => 0) (fun v => psiRawSlope d (Fintype.card V) w C (A y v)) +
      ((d:ℝ)+1)*Real.log 2) ≤ Y/16)
    (hwide : ∀ v, ((E:ℝ)+J)*(A' v+psiRawSlope d (Fintype.card V) w C (A' v)+
      ((d:ℝ)+1)*Real.log 2) ≤ Y/16)
    (sample : Finset Rows) (hsize : sample.card = ⌈R^31⌉₊^2)
    (hfin : ∀ l (x : Rows), (sample.filter fun y => x+y ∈ bad l).card ≤ c)
    (hinf : ∀ l (x : Rows), (sample.filter fun y => x+y ∈ bad' l).card ≤ c)
    (hcn : c ≤ sample.card) :
    jetRowCosts q place J (fun u y k (_ : Unit) => letterCoeff (p u) (fun j => algebraicJet (fun l => der l) (ev y) ((axis j).elim 1 x)) k)
      R c (Y*R^70) (Y*R^70) (Y*R^70) := by
  have hq := Real.log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast (Fact.out : q.Prime).one_le)
  refine rank61SingleJetRows q place J p (fun y j => algebraicJet (fun l => der l) (ev y) ((axis j).elim 1 x))
    R c Y M bad bad' (fun y => D y*((D y)^w*Z)) (L*(L^w*Z))
    (fun y => (psiRawFlow_commonPrice w (hD y) hZ).1) (psiRawFlow_commonPrice w hL hZ).1
    ?_
    (fun v hv y hy => psiRawFlow_commonOrd v _ _ _ w (hord v hv y hy))
    bits E (Real.exp (-(G+w*U+Real.log q))) (Real.exp U) H A
    (fun y v => psiRawSlope d (Fintype.card V) w C (A y v)) A'
    (fun v => psiRawSlope d (Fintype.card V) w C (A' v))
    (Real.exp_pos _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    (Real.one_le_exp_iff.mpr hU) hpoly hdeg ?_ (Real.exp_le_exp.mpr hk) ?_ hm hA
    (fun y v => psiRawSlope_nonneg _ _ _ hC (hA y v)) hA'
    (fun v => psiRawSlope_nonneg _ _ _ hC (hA' v)) hmass
    ?_ ?_
    hH hHY hR hy hf hbits₀ hfac ?_ ?_ hrange hwide sample hsize hfin hinf hcn
  · intro y j
    cases h : axis j with
    | some t =>
      exact psiRawFlow_jetClear x der W hw (ev y) (he y) hwdeg hW (hclear y) t
    | none =>
      intro k _ z _
      simp only [Option.elim,rankSingleFlowOne]
      split
      · exact ⟨z,mul_one _⟩
      · exact ⟨0,by simp⟩
  · intro v y hy j k
    cases h : axis j with
    | some t =>
      exact psiRawFlow_recv q (algebraMap F (receiveField F q place ((receivingIndex F place).symm v))) x der W hw (ev y) (he y) hwdeg hG hU
        (hrec v y hy).1 (hrec v y hy).2 t k
    | none =>
      simp only [Option.elim,rankSingleFlowOne]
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
      simp only [Option.elim,rankSingleFlowOne]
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
      simp only [Option.elim,rankSingleFlowOne]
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
#print axioms rank61SingleAxisRows
end Q484.Signed.Direct
