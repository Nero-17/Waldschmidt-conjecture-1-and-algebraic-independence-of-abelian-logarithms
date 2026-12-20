import Q484.SignedFull.DirectPsiRawFlowRecv
import Q484.SignedFull.DirectPsiRawJetSample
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

theorem psiRawFlowSample {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    (e : Fin d ≃ Col I (PairIndex I)) (eF b : ℕ) (BF : ℝ) {r : ℕ} (hr : 1 ≤ r)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (extra : ℕ := 0) :
    ∃ c : ℕ, Fintype.card (I ⊕ (Bool × Fin 2)) + extra ≤ c ∧ ∀ᶠ i in atTop,
    let m := seq i
    let N := m^(2*r)
    let R := smoothR m
    let Y := (m:ℝ)*R^(b+200)
    let q₁ := ⌊(N:ℝ)^ε⌋₊
    ∀ [NeZero N] {F : Type} [Field F] [NumberField F] [Algebra Base F] [IsScalarTower ℚ Base F]
      (_hfield : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ BF*(m:ℝ)^eF)
      {S V K T : Type} [Fintype S] [Fintype V] [Field K] [CommRing T] [Algebra K T] [Algebra K F],
    let recv := receivingPlaces F place
    ∀ (J : ℕ) (p : S → MvPolynomial V F)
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
    (ha : ∀ w x, (univ.filter fun a : (I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N) => x + orbitShiftRow e a ∈ bad' w).card * q₁ ≤
      Fintype.card ((I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N)))
    (hb : ∀ w ∈ recv, ∀ x, (univ.filter fun a : (I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N) => x + orbitShiftRow e a ∈ bad w).card * q₁ ≤
      Fintype.card ((I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N)))
    (loci : FinitePlace F → (Fin d → ZMod N) → (I ⊕ (Bool × Fin 2)) → Finset (ZMod N × ZMod N))
    (hl : ∀ l ∉ recv, ∀ x, (∑ j, (loci l x j).card) ≤ c)
    (ho : ∀ l ∉ recv, ∀ x y, y (e.symm .scalar) = 0 → (∀ j, y (e.symm (.center j)) = 0) →
      x+y ∈ bad l → ∃ j, orbitShiftPair e j (x+y) ∈ loci l x j),
    jetRowCosts q place J (fun u y k (_ : Unit) => letterCoeff (p u) (fun j => algebraicJet (fun l => der l) (ev y) (x j)) k)
      R c (Y*R^70) (Y*R^70) (Y*R^70) := by

  obtain ⟨c,hc,hev⟩ := psiRawJetSample q place scale e eF b BF hr hε hε' extra
  refine ⟨c,hc,?_⟩
  filter_upwards [hev] with i hi
  intro m N R Y q₁ _ F _ _ _ _ hfield S V K T _ _ _ _ _ _ recv J p x der W hw ev he w hwdeg
    M G U C hG hU hC bad bad' D L Z hD hL hZ hclear hW hord bits E H A A' hpoly hdeg hrec
    hk hiδ hm hA hA' hmass hfieldMass hall hgood hH hHY hbits₀ hfac hd hl₀ hrange hwide ha hb loci hl ho
  have hq := Real.log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast (Fact.out : q.Prime).one_le)
  refine hi (F:=F) hfield J p (fun y j => algebraicJet (fun l => der l) (ev y) (x j))
    M bad bad' (fun y => D y*((D y)^w*Z)) (L*(L^w*Z))
    (fun y => (psiRawFlow_commonPrice w (hD y) hZ).1) (psiRawFlow_commonPrice w hL hZ).1
    (fun y j => psiRawFlow_jetClear x der W hw (ev y) (he y) hwdeg hW (hclear y) j)
    (fun v hv y hy => psiRawFlow_commonOrd v _ _ _ w (hord v hv y hy))
    bits E (Real.exp (-(G+w*U+Real.log q))) (Real.exp U) H A
    (fun y v => psiRawSlope d (Fintype.card V) w C (A y v)) A'
    (fun v => psiRawSlope d (Fintype.card V) w C (A' v))
    (Real.exp_pos _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    (Real.one_le_exp_iff.mpr hU) hpoly hdeg ?_ (Real.exp_le_exp.mpr hk) ?_ hm hA
    (fun y v => psiRawSlope_nonneg _ _ _ hC (hA y v)) hA'
    (fun v => psiRawSlope_nonneg _ _ _ hC (hA' v)) hmass
    (fun v y j k _ => directPsiRawFlow x der W hw (ev y) (he y) v.embedding hC
      (hfieldMass v) hwdeg (hA y v) (hall v y) j k)
    (fun v y hy j k _ => directPsiRawFlow x der W hw (ev y) (he y) v.embedding hC
      (hfieldMass v) hwdeg (hA' v) (hgood v y hy) j k)
    hH hHY hbits₀ hfac ?_ ?_ hrange hwide ha hb loci hl ho
  · intro v y hy j k
    exact psiRawFlow_recv q _ x der W hw (ev y) (he y) hwdeg hG hU
      (hrec v y hy).1 (hrec v y hy).2 j k
  · rw [Real.exp_neg, one_div, inv_inv]
    exact Real.exp_le_exp.mpr hiδ
  · intro y
    rw [(psiRawFlow_commonPrice w (hD y) hZ).2]
    exact hd y
  · rw [(psiRawFlow_commonPrice w hL hZ).2]
    exact hl₀

#print axioms psiRawFlowSample
end Q484.Signed.Direct
