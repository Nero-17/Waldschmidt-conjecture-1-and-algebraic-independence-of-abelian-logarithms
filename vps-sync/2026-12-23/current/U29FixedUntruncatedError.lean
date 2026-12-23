import U29UntruncatedTraceError

namespace Q484.Unnumbered20
open Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Q484.Scales
open Q484.Local Q484.Division Q484.Compression Q484.MovingCompare NumberField Polynomial
open scoped NumberField Classical Matrix.Norms.Operator
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
noncomputable section

private theorem fixedProjection29 {J K : Type} [Fintype J] [Fintype K]
    (e : J ≃ K) (Y : J → ℝ) (v : EuclideanSpace ℂ K) (f : K → ℝ)
    (hv : ∀ x, (v x).re = f x) :
    frob (Y - f ∘ e) ≤ ‖traceVector (Y ∘ e.symm) - v‖ := by
  have h := realProjection_bound (Y ∘ e.symm) (fun x => v x)
  change ‖traceVector (Y ∘ e.symm) - traceVector (fun x => (v x).re)‖ ≤
    ‖v - traceVector (Y ∘ e.symm)‖ at h
  rw [funext hv,norm_sub_rev v] at h
  have sub : traceVector (Y ∘ e.symm - f) = traceVector (Y ∘ e.symm) - traceVector f := by
    ext x : 1
    simp [traceVector]
  rw [← sub,traceVector_norm] at h
  refine le_trans (le_of_eq ?_) h
  unfold frob
  congr 1
  refine Fintype.sum_equiv e _ _ ?_
  intro x
  simp only [Pi.sub_apply,Function.comp_apply,Equiv.symm_apply_apply] <;> rfl

private theorem fixedWeights29 {Ω J : Type} [Fintype Ω] [Fintype J]
    (T Z : Ω → J → ℂ) (w c : Ω → ℂ) (t b : ℕ) (R₀ prec : ℝ)
    (hp : 0 ≤ prec) (ht : ∀ i, arrayNorm (T i) + 1 ≤ R₀)
    (he : ∀ i, arrayNorm (T i - Z i) ≤ (2:ℝ)^(-prec))
    (hc : ∀ i, ‖w i - c i‖ ≤ 1/2^b) :
    ‖(∑ i, w i • powerVector (Z i) t) - ∑ i, c i • powerVector (Z i) t‖ ≤
      (Fintype.card Ω:ℝ)*(1/2^b)*R₀^t := by
  rw [← Finset.sum_sub_distrib,mul_assoc]
  refine (norm_sum_le _ _).trans ?_
  have one : (2:ℝ)^(-prec) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr hp)
  rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  have rev : arrayNorm (Z i - T i) = arrayNorm (T i - Z i) := by
    unfold arrayNorm arraySq
    simp only [Pi.sub_apply,norm_sub_rev (Z i _) (T i _)]
  have hz := arrayNorm_add_le (Z i - T i) (T i)
  rw [sub_add_cancel,rev,add_comm] at hz
  have hR := hz.trans ((add_le_add le_rfl ((he i).trans one)).trans (ht i))
  rw [← sub_smul,norm_smul]
  exact mul_le_mul (hc i) ((tracePower_norm (Z i) t).trans_le
    (pow_le_pow_left₀ (arrayNorm_nonneg _) hR t)) (norm_nonneg _) (by positivity)

/-- Error before discarding Laurent coefficients, for a prescribed rounding. -/
theorem u29_fixed_untruncated_error {κ Ω : Type} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    {s d t : ℕ} (N b bits : ℕ) (hN : t*(b+s*(b+b)+b)+b ≤ N)
    (U : Ω → (Fin s → Fin 2) → ℕ → Matrix κ κ ℂ)
    (L : Ω → Matrix (EndIndex s d) κ ℂ) (R : Ω → Matrix κ (EndIndex s d) ℂ)
    (weight : Ω → ℂ)
    (M' : Ω → (Fin s → Fin 2) → ℕ → Matrix κ κ GaussianInt[X])
    (L' : Ω → Matrix (EndIndex s d) κ GaussianInt[X])
    (R' : Ω → Matrix κ (EndIndex s d) GaussianInt[X]) (q : Ω → GaussianInt[X])
    (Zpre : StationStreams s d t → ℝ) (M a δ R₀ prec D E H : ℝ)
    (hm : 0 ≤ M) (ha : 0 ≤ a) (hd : 0 ≤ δ) (hp : 0 ≤ prec)
    (hw : (Fintype.card κ : ℝ)*a ≤ (2:ℝ)^(-(bits:ℝ)))
    (hu : a ≤ (2:ℝ)^(-(bits:ℝ)))
    (hbudget : ((s:ℝ)+2)*M^(s+1)*(2:ℝ)^(-(bits:ℝ)) ≤ δ)
    (hδ : Real.sqrt (Fintype.card (Entry s d))*δ ≤ (2:ℝ)^(-prec))
    (hc : ∀ i, ‖weight i‖ ≤ (2:ℝ)^E)
    (hb : (Fintype.card Ω : ℝ) ≤ (2:ℝ)^D)
    (hh : (t:ℝ)*R₀^(t-1) ≤ (2:ℝ)^H)
    (hq : ∀ i, ‖weight i - gaussianEval gaussianPlus N 2 (q i) *
      (2:ℂ)^(t*(b+s*(b+b)+b))‖ ≤ 1/2^b) :
    let T := fun i => roundChain (U i) (L i) (R i)
    let V := fun i w n => (M' i w n).map (gaussianEval gaussianPlus (b+b) 2)
    let A := fun i => (L' i).map (gaussianEval gaussianPlus b 2)
    let B := fun i => (R' i).map (gaussianEval gaussianPlus b 2)
    let p := fun x : ChainEntries s d t => ∑ i, weightedChain (q i) (M' i) (L' i) (R' i) x
    (∀ i, arrayNorm (T i) + 1 ≤ R₀) →
    (∀ x : ChainEntries s d t, (∑ i, weight i * ∏ j, T i (x j)) =
      traceVector Zpre ((streamEntries s d t).symm x)) →
    (∀ i (j : Entry s d), ‖roundLeft (L i) j‖ ≤ M ∧ ‖roundRight (B i) j‖ ≤ M ∧
      (∀ x y, ‖roundLeft (L i) j x y - roundLeft (A i) j x y‖ ≤ a) ∧
      ∀ x y, ‖roundRight (R i) j x y - roundRight (B i) j x y‖ ≤ a) →
    (∀ i w n, n < s → ‖U i w n‖ ≤ M ∧ ‖V i w n‖ ≤ M ∧
      ∀ x y, ‖U i w n x y - V i w n x y‖ ≤ a) →
    frob (Zpre - u29Full N (p ∘ streamEntries s d t)) ≤
      (2:ℝ)^(-prec+D+E+H) + (Fintype.card Ω:ℝ)*(1/2^b)*R₀^t := by
  intro T V A B p ht hsum hep hst
  let Z := fun i => roundChain (V i) (A i) (B i)
  have he (i : Ω) : arrayNorm (T i - Z i) ≤ (2:ℝ)^(-prec) := by
    refine (arrayNorm_of_uniform_error _ _ δ hd ?_).trans hδ
    intro j
    obtain ⟨left,right,el,er⟩ := hep i j
    let w := j.1 0
    obtain ⟨len,fst,snd,mem⟩ := roundPairs_spec (U i w) (V i w) s
    have steps : ∀ z ∈ roundPairs (U i w) (V i w) s,
        ‖z.1‖ ≤ M ∧ ‖z.2‖ ≤ M ∧ ‖z.1 - z.2‖ ≤ (2:ℝ)^(-(bits:ℝ)) := by
      intro z hz
      obtain ⟨n,hn,rfl⟩ := mem z hz
      obtain ⟨h₁,h₂,h₃⟩ := hst i w n hn
      exact ⟨h₁,h₂,(entry_op_error _ _ a ha h₃).trans hw⟩
    have chain := opRound_chain (roundLeft (L i) j) (roundLeft (A i) j)
      (roundPairs (U i w) (V i w) s) (roundRight (R i) j) (roundRight (B i) j)
      M ((2:ℝ)^(-(bits:ℝ))) hm (by positivity) left
      ((entry_op_error _ _ a ha el).trans hw) steps right
      ((entry_op_error _ _ a ha er).trans (by simpa using hu))
    rw [fst,snd,len] at chain
    unfold T Z
    rw [roundChain_contract,roundChain_contract]
    exact (scalar_op_error _ _).trans (chain.trans hbudget)
  let shift := t*(b+s*(b+b)+b)
  have hs : shift ≤ N := (Nat.le_add_right _ b).trans hN
  let c := fun i => gaussianEval gaussianPlus (N-shift) 2 (q i)
  have ec (i : Ω) : ‖weight i - c i‖ ≤ 1/2^b := by
    have split : (2:ℂ)^N = 2^(N-shift)*2^shift := by rw [← pow_add,Nat.sub_add_cancel hs]
    have eq : gaussianEval gaussianPlus N 2 (q i) * (2:ℂ)^shift = c i := by
      simp only [c,gaussianEval,zpow_neg,zpow_natCast,split]
      field_simp
    rw [← eq]
    exact hq i
  let out := ∑ i, c i • powerVector (Z i) t
  let e := streamEntries s d t
  have read (x : ChainEntries s d t) : (out x).re = u29Full N p x := by
    have h := roundChain_sum q M' L' R' (N-shift) b (b+b) b x
    dsimp only at h
    rw [show N-shift + t*(b+s*(b+b)+b) = N from Nat.sub_add_cancel hs] at h
    exact h
  refine (fixedProjection29 e Zpre out (u29Full N p) read).trans ?_
  have orig : (∑ i, weight i • powerVector (T i) t) = traceVector (Zpre ∘ e.symm) := by
    ext x : 1
    simpa [powerVector,arrayPower,traceVector,e] using hsum x
  rw [← orig]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ i, weight i • powerVector (Z i) t) _).trans
    (add_le_add ?_ (fixedWeights29 T Z weight c t b R₀ prec hp ht he ec))
  simpa only [smul_sub,Finset.sum_sub_distrib] using
    weighted_power_error T Z weight t R₀ prec D E H hp ht he hc hb hh

#print axioms u29_fixed_untruncated_error
end
end Q484.Unnumbered20
