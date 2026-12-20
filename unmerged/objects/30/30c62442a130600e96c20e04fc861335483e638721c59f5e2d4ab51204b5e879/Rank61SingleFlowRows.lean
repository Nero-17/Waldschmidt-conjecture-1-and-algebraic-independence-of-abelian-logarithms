import Q484.HeightFull.Rank61SinglePaidRows
import Q484.SignedFull.DirectPsiRawFlowRecv
import Q484.SignedFull.DirectPsiRawPaidRows
import Q484.SignedFull.DirectPsiRawJetClear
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
theorem rank61SingleJetRows (J : ℕ) (p : S → MvPolynomial V F)
    (raw : Rows → V → (Fin d → ℕ) → F) (R : ℝ) (c : ℕ) (Y M : ℝ)
    (bad : FinitePlace F → Finset Rows) (bad' : InfinitePlace F → Finset Rows)
    (D : Rows → Ideal (𝓞 F)) (L : Ideal (𝓞 F))
    (hD : ∀ y, D y ≠ ⊥) (hL : L ≠ ⊥)
    (hclear : ∀ y i, JetClears (D y) (D y) 1 J (raw y i))
    (hord : ∀ v ∉ receivingPlaces F place, ∀ y, y ∉ bad v →
      emultiplicity v.maximalIdeal.asIdeal (D y) ≤ emultiplicity v.maximalIdeal.asIdeal L)
    (bits E : ℕ) (δ K H : ℝ) (A B : Rows → InfinitePlace F → ℝ) (A' B' : InfinitePlace F → ℝ)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hK : 1 ≤ K)
    (hpoly : ∀ u m, IdealClears (Ideal.span {((2:𝓞 F)^bits)}) ((p u).coeff m))
    (hdeg : ∀ u, (p u).totalDegree ≤ E)
    (hrec : ∀ (v : ↥(receivingPlaces F place)) y, y ∉ bad v.val → ∀ i k,
      ‖algebraMap F (receiveField F q place ((receivingIndex F place).symm v)) (raw y i k)‖ *
        δ^(∑ j, k j) ≤ K)
    (hk : K ≤ Real.exp M) (hiδ : 1/δ ≤ Real.exp M)
    (hm : ((E:ℝ)+J)*M ≤ Y/4)
    (hA : ∀ y v, 0 ≤ A y v) (hB : ∀ y v, 0 ≤ B y v)
    (hA' : ∀ v, 0 ≤ A' v) (hB' : ∀ v, 0 ≤ B' v)
    (hmass : ∀ (v : InfinitePlace F) u, simplexMass (MvPolynomial.map v.embedding (p u)) ≤ Real.exp H)
    (hall : ∀ (v : InfinitePlace F) y i j, (∑ t,j t) ≤ J →
      ‖v.embedding (raw y i j)‖ ≤ Real.exp (A y v + B y v * (∑ t,j t : ℕ)))
    (hgood : ∀ (v : InfinitePlace F) y, y ∉ bad' v → ∀ i j, (∑ t,j t) ≤ J →
      ‖v.embedding (raw y i j)‖ ≤ Real.exp (A' v + B' v * (∑ t,j t : ℕ)))
    (hH : 0 ≤ H) (hHY : H ≤ Y/16)
    (hR : 2 ≤ R) (hy : R^200 ≤ Y)
    (hf : ballThreshold F / Real.log 2 ≤ Y)
    (hbits₀ : (bits:ℝ) ≤ Y/32) (hfac : Real.log (J.factorial:ℝ) ≤ Y/32)
    (hd : ∀ y, ((E:ℝ)+J)*normalizedLogNorm (D y) ≤ Y/16)
    (hl₀ : ((E:ℝ)+J)*normalizedLogNorm L ≤ Y/16)
    (hrange : ∀ y, ((E:ℝ)+J)*(coefficientCost ∅ (fun _ => 0) (A y) +
      coefficientCost ∅ (fun _ => 0) (B y) + ((d:ℝ)+1)*Real.log 2) ≤ Y/16)
    (hwide : ∀ v, ((E:ℝ)+J)*(A' v+B' v+((d:ℝ)+1)*Real.log 2) ≤ Y/16)
    (sample : Finset Rows) (hsize : sample.card = ⌈R^31⌉₊^2)
    (hfin : ∀ l (x : Rows), (sample.filter fun y => x+y ∈ bad l).card ≤ c)
    (hinf : ∀ l (x : Rows), (sample.filter fun y => x+y ∈ bad' l).card ≤ c)
    (hcn : c ≤ sample.card) :
    jetRowCosts q place J (fun u y k (_ : Unit) => letterCoeff (p u) (raw y) k)
      R c (Y*R^70) (Y*R^70) (Y*R^70) := by
  let Q := Ideal.span {((2:𝓞 F)^bits)}
  refine rank61SinglePaidRows q place J p raw R c Y M bad bad'
    (fun y => Q*((D y)^(E+J)*factorialIdeal J)) (Q*(L^(E+J)*factorialIdeal J))
    (fun y => (psiRawJetPrice bits E J (hD y)).1) (psiRawJetPrice bits E J hL).1
    ?_ (fun v hv y hy => psiRawJetOrd v Q (D y) L E J (hord v hv y hy))
    bits E δ K H A B A' B' hδ hδ₁ hK hpoly hdeg hrec (by linarith only [hbits₀,Nat.cast_nonneg (α:=ℝ) bits]) hk hiδ hm
    hA hB hA' hB' hmass hall hgood hH hHY hR hy hf ?_ ?_
    hrange hwide sample hsize hfin hinf hcn
  · intro u y k hk'
    rw [pow_add]
    exact psiRawJetClear (p u) (raw y) (hdeg u) (hpoly u) (hclear y) k hk'
  · intro y
    rw [(psiRawJetPrice bits E J (hD y)).2]
    linarith only [hd y,hfac,hbits₀,mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) bits)
      (show Real.log 2 ≤ 1 by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])]
  · rw [(psiRawJetPrice bits E J hL).2]
    linarith only [hl₀,hfac,hbits₀,mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) bits)
      (show Real.log 2 ≤ 1 by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])]

#print axioms rank61SingleJetRows

open Q484.Scales Filter
theorem rank61SingleFlowRows {K T : Type} [Fintype V] [Field K] [CommRing T]
    [Algebra K T] [Algebra K F] (R Y : ℝ) (c : ℕ)
    (hR : 2 ≤ R) (hy : R^200 ≤ Y) (hf : ballThreshold F / Real.log 2 ≤ Y)
    (J : ℕ) (p : S → MvPolynomial V F)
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
    jetRowCosts q place J (fun u y k (_ : Unit) => letterCoeff (p u) (fun j => algebraicJet (fun l => der l) (ev y) (x j)) k)
      R c (Y*R^70) (Y*R^70) (Y*R^70) := by
  have hq := Real.log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast (Fact.out : q.Prime).one_le)
  refine rank61SingleJetRows q place J p (fun y j => algebraicJet (fun l => der l) (ev y) (x j))
    R c Y M bad bad' (fun y => D y*((D y)^w*Z)) (L*(L^w*Z))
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
    hH hHY hR hy hf hbits₀ hfac ?_ ?_ hrange hwide sample hsize hfin hinf hcn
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

#print axioms rank61SingleFlowRows
end Q484.Signed.Direct
