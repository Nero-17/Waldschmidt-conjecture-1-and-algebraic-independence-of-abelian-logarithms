import U29ActualTraceRoundRead
import U29ActualAssignedMass
import Q484.MovingCompare.VarGaussian
import Q484.Spectral.EntryRound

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

def u29Full {J : Type} (N : ℕ) (p : J → GaussianInt[X]) (j : J) : ℝ :=
  ∑ k ∈ gaussianSupport N (p j), (gaussianRealCoeff N (p j) k : ℝ) * (2 : ℝ)^k

private theorem localRound29 {κ : Type} [Fintype κ] [DecidableEq κ] {s d bits : ℕ}
    (U V : (Fin s → Fin 2) → ℕ → Matrix κ κ ℂ)
    (L L' : Matrix (EndIndex s d) κ ℂ) (R R' : Matrix κ (EndIndex s d) ℂ)
    (M a δ prec : ℝ) (hm : 0 ≤ M) (hr : 0 ≤ a)
    (hw : (Fintype.card κ : ℝ)*a ≤ (2:ℝ)^(-(bits:ℝ)))
    (hu : a ≤ (2:ℝ)^(-(bits:ℝ)))
    (hd : 0 ≤ δ)
    (hbudget : ((s:ℝ)+2)*M^(s+1)*(2:ℝ)^(-(bits:ℝ)) ≤ δ)
    (hδ : Real.sqrt (Fintype.card (Entry s d))*δ ≤ (2:ℝ)^(-prec))
    (hep : ∀ j : Entry s d, ‖roundLeft L j‖ ≤ M ∧ ‖roundRight R' j‖ ≤ M ∧
      (∀ i k, ‖roundLeft L j i k - roundLeft L' j i k‖ ≤ a) ∧
      ∀ i k, ‖roundRight R j i k - roundRight R' j i k‖ ≤ a)
    (hst : ∀ w n, n < s → ‖U w n‖ ≤ M ∧ ‖V w n‖ ≤ M ∧
      ∀ i k, ‖U w n i k - V w n i k‖ ≤ a) :
    arrayNorm (roundChain U L R - roundChain V L' R') ≤ (2:ℝ)^(-prec) := by
  refine (arrayNorm_of_uniform_error _ _ δ hd ?_).trans hδ
  intro j
  obtain ⟨hl,hr',el,er⟩ := hep j
  obtain ⟨len,h₁,h₂,mem⟩ := roundPairs_spec (U (j.1 0)) (V (j.1 0)) s
  rw [roundChain_contract,roundChain_contract,← h₁,← h₂]
  refine (scalar_op_error _ _).trans ((opRound_chain _ _ (roundPairs (U (j.1 0)) (V (j.1 0)) s)
    _ _ M ((2:ℝ)^(-(bits:ℝ))) hm (by positivity) hl
    ((entry_op_error _ _ a hr el).trans hw) ?_ hr'
    ((entry_op_error _ _ a hr er).trans (by simpa using hu))).trans ?_)
  · intro p h
    obtain ⟨n,hn,rfl⟩ := mem p h
    obtain ⟨h₁,h₂,h₃⟩ := hst (j.1 0) n hn
    exact ⟨h₁,h₂,(entry_op_error _ _ a hr h₃).trans hw⟩
  · rw [len]
    exact hbudget

private theorem fullRound29 {κ Ω : Type} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    {s d t : ℕ} (N b : ℕ) (hN : t*(b+s*(b+b)+b)+b ≤ N)
    (T : Ω → Entry s d → ℂ) (weight : Ω → ℂ)
    (M : Ω → (Fin s → Fin 2) → ℕ → Matrix κ κ GaussianInt[X])
    (L : Ω → Matrix (EndIndex s d) κ GaussianInt[X])
    (R : Ω → Matrix κ (EndIndex s d) GaussianInt[X]) (q : Ω → GaussianInt[X])
    (Zpre : StationStreams s d t → ℝ) (R₀ prec D E H : ℝ)
    (hp : 0 ≤ prec) (ht : ∀ i, arrayNorm (T i) + 1 ≤ R₀)
    (hc : ∀ i, ‖weight i‖ ≤ (2:ℝ)^E)
    (hb : (Fintype.card Ω : ℝ) ≤ (2:ℝ)^D)
    (hh : (t:ℝ)*R₀^(t-1) ≤ (2:ℝ)^H)
    (hsum : ∀ x : ChainEntries s d t,
      (∑ i, weight i * ∏ j, T i (x j)) = traceVector Zpre ((streamEntries s d t).symm x))
    (hq : ∀ i, ‖weight i - gaussianEval gaussianPlus N 2 (q i) *
      (2:ℂ)^(t*(b+s*(b+b)+b))‖ ≤ 1/2^b) :
    let Z := fun i => roundChain (fun w j => (M i w j).map (gaussianEval gaussianPlus (b+b) 2))
      ((L i).map (gaussianEval gaussianPlus b 2)) ((R i).map (gaussianEval gaussianPlus b 2))
    let p := fun x : ChainEntries s d t => ∑ i, weightedChain (q i) (M i) (L i) (R i) x
    (∀ i, arrayNorm (T i - Z i) ≤ (2:ℝ)^(-prec)) →
    frob (Zpre - u29Full N (p ∘ streamEntries s d t)) ≤
      (2:ℝ)^(-prec+D+E+H) + (Fintype.card Ω:ℝ)*(1/2^b)*R₀^t := by
  intro Z p he
  let shift := t*(b+s*(b+b)+b)
  have hs : shift ≤ N := (Nat.le_add_right _ b).trans hN
  let c := fun i => gaussianEval gaussianPlus (N-shift) 2 (q i)
  have ec (i : Ω) : ‖weight i - c i‖ ≤ 1/2^b := by
    have hpow : (2:ℂ)^N = 2^(N-shift)*2^shift := by rw [← pow_add,Nat.sub_add_cancel hs]
    have val : gaussianEval gaussianPlus N 2 (q i) * (2:ℂ)^shift = c i := by
      simp only [c,gaussianEval,zpow_neg,zpow_natCast,hpow]
      field_simp
    rw [← val]
    exact hq i
  have hz (i : Ω) : arrayNorm (Z i) ≤ R₀ := by
    have h := arrayNorm_add_le (Z i - T i) (T i)
    rw [sub_add_cancel] at h
    have rev : arrayNorm (Z i - T i) = arrayNorm (T i - Z i) := by
      unfold arrayNorm arraySq
      simp only [Pi.sub_apply,norm_sub_rev (Z i _) (T i _)]
    rw [rev,add_comm] at h
    exact h.trans ((add_le_add le_rfl ((he i).trans
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr hp)))).trans (ht i))
  let orig := ∑ i, weight i • powerVector (T i) t
  let mid := ∑ i, weight i • powerVector (Z i) t
  let out := ∑ i, c i • powerVector (Z i) t
  have h₁ : ‖orig - mid‖ ≤ (2:ℝ)^(-prec+D+E+H) := by
    simpa only [orig,mid,smul_sub,Finset.sum_sub_distrib] using
      weighted_power_error T Z weight t R₀ prec D E H hp ht he hc hb hh
  have h₂ : ‖mid - out‖ ≤ (Fintype.card Ω:ℝ)*(1/2^b)*R₀^t := by
    unfold mid out
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have term (i : Ω) : ‖weight i • powerVector (Z i) t - c i • powerVector (Z i) t‖ ≤
        (1/2^b)*R₀^t := by
      rw [← sub_smul,norm_smul]
      exact mul_le_mul (ec i) ((tracePower_norm (Z i) t).trans_le
        (pow_le_pow_left₀ (arrayNorm_nonneg _) (hz i) t)) (norm_nonneg _) (by positivity)
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc] using
      Finset.sum_le_sum (s:=Finset.univ) (fun i _ => term i)
  let e := streamEntries s d t
  have ho : orig = traceVector (Zpre ∘ e.symm) := by
    ext x : 1
    simpa [orig,powerVector,arrayPower,traceVector,e] using hsum x
  have hv : (fun x => (out x).re) = u29Full N p := by
    funext x
    have h := roundChain_sum q M L R (N-shift) b (b+b) b x
    dsimp only at h
    rw [show N-shift + t*(b+s*(b+b)+b) = N from Nat.sub_add_cancel hs] at h
    exact h
  have bound : ‖orig - out‖ ≤ (2:ℝ)^(-prec+D+E+H) + (Fintype.card Ω:ℝ)*(1/2^b)*R₀^t := by
    rw [← sub_add_sub_cancel orig mid out]
    exact (norm_add_le _ _).trans (add_le_add h₁ h₂)
  have proj := realProjection_bound (Zpre ∘ e.symm) (fun j => out j)
  change ‖traceVector (Zpre ∘ e.symm) - traceVector (fun j => (out j).re)‖ ≤
    ‖out - traceVector (Zpre ∘ e.symm)‖ at proj
  rw [hv,← ho,norm_sub_rev out orig] at proj
  have hf : frob (Zpre ∘ e.symm - u29Full N p) ≤ (2:ℝ)^(-prec+D+E+H) + (Fintype.card Ω:ℝ)*(1/2^b)*R₀^t := by
    rw [← traceVector_norm,show traceVector (Zpre ∘ e.symm - u29Full N p) =
      traceVector (Zpre ∘ e.symm) - traceVector (u29Full N p) by
        ext j : 1; simp [traceVector],← ho]
    exact proj.trans bound
  refine le_trans (le_of_eq ?_) hf
  unfold frob
  congr 1
  refine Fintype.sum_equiv e _ _ ?_
  intro j
  simp only [Pi.sub_apply,Function.comp_apply,Equiv.symm_apply_apply] <;> rfl

variable {F L : Type} [Field F] [NumberField F] [Fintype L]
    (H I : Type) [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
    {n rows N ℓ : ℕ} (A digits ρ t : ℕ) (B cap : ℝ)
    (places : Finset (Ideal (𝓞 F)))
    (good : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Prop)
    [∀ v i, DecidablePred (good v i)]
    (Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → SliceArray n rows N ℓ ℂ)
    (lift : Ideal (𝓞 F) → L → F)
    (Zpre : StationStreams (rows*ℓ) (Fintype.card (sliceData n rows N ℓ)) t → ℝ)

theorem u29_untruncated_trace_error (W : ℝ) (b N₀ : ℕ)
    (hN : t*(b+(rows*ℓ)*(b+b)+b)+b ≤ N₀)
    (hcap : 1 ≤ cap) (hB : cap + 2 / (2:ℝ)^digits ≤ B) (hd : cap ≤ 2^digits)
    (hWB : W + 2 / (2:ℝ)^digits ≤ B) (hWd : W ≤ 2^digits)
    (hw : ∀ v ∈ places, ∀ i, ∀ σ ∈ Finset.univ.filter (good v i), ‖σ (lift v i)‖ ≤ W)
    (h : U29TraceBlocks H I A digits ρ t B cap places good Y lift Zpre) :
    let T := ↥places × L × (F →ₐ[ℚ] ℂ)
    let State := Fin A × (I × H)
    let d := Fintype.card (sliceData n rows N ℓ)
    let Endpt := EndIndex (rows*ℓ) d
    let weight := u29TraceWeight places good lift
    let s := rows*ℓ
    let shift := t*(b+s*(b+b)+b)
    ∃ (blocks : T → ℕ → Fin 2 → Fin A → Matrix H H ℂ)
      (change : T → ℕ → Fin 2 → Matrix State State ℂ)
      (right : T → Matrix State Endpt ℂ)
      (left : T → Matrix Endpt State ℂ)
      (P : T → ℕ → Fin 2 → Matrix State (Fin ρ) ℂ)
      (Q : T → ℕ → Fin 2 → Matrix (Fin ρ) State ℂ),
      let M := fun z : T => fun w : Fin (rows*ℓ) → Fin 2 => fun i : ℕ =>
        let b := chainLetter w i
        assignedBlocks (repeatedInput I (blocks z i b)) + P z i b * Q z i b
      (∀ z i b, P z i b * Q z i b = change z i b) ∧
      (∀ z i b a j k, EntryRange digits B (blocks z i b a j k)) ∧
      (∀ z i b j k, EntryRange digits B (P z i b j k)) ∧
      (∀ z i b j k, EntryRange digits B (Q z i b j k)) ∧
      (∀ z i j, EntryRange digits B (right z i j)) ∧
      (∀ z i j, EntryRange digits B (left z i j)) ∧
      (∀ z, EntryRange digits B (weight z)) ∧
      (∀ z : T, good z.1.val z.2.1 z.2.2 → ‖weight z‖ ≤ W) ∧
      (∀ z : T, ¬good z.1.val z.2.1 z.2.2 → weight z = 0) ∧
      (∀ z : T, ∀ j : SliceSlot n rows N ℓ, good z.1.val z.2.1 z.2.2 →
        (left z * gaugeProduct (M z (sliceWord n rows N ℓ j)) (rows*ℓ) * right z)
          (sliceOutput n rows N ℓ j) (sliceInput n rows N ℓ j) =
            Y z.1.val z.2.1 z.2.2 j.1 j.2) ∧
      (∀ x : ChainEntries (rows*ℓ) d t,
        (∑ z : T, weight z * ∏ i, roundChain (M z) (left z) (right z) (x i)) =
          traceVector Zpre ((streamEntries (rows*ℓ) d t).symm x)) ∧
      ∃ (c' : T → Fin s → Fin 2 → Fin A → Matrix H H GaussianInt[X])
        (P' : T → Fin s → Fin 2 → Matrix State (Fin ρ) GaussianInt[X])
        (Q' : T → Fin s → Fin 2 → Matrix (Fin ρ) State GaussianInt[X])
        (L' : T → Matrix (EndIndex s d) State GaussianInt[X])
        (R' : T → Matrix State (EndIndex s d) GaussianInt[X])
        (q : T → GaussianInt[X]),
        (∀ z (w : Fin s → Fin 2) n, ∀ hn : n < s,
          let U := assignedBlocks (repeatedInput I (blocks z n (w ⟨n,hn⟩))) +
            change z n (w ⟨n,hn⟩)
          let S := assignedStation (c' z) (P' z) (Q' z) w n
          let V := S.map (gaussianEval gaussianPlus (b+b) 2)
          let M := (Fintype.card State : ℝ) *
            (2^digits + ρ * ((2:ℝ)^digits * 2^digits) + assignedDigitError ρ b digits)
          ‖U‖ ≤ M ∧ ‖V‖ ≤ M ∧
          (∀ i j, ‖U i j - V i j‖ ≤ assignedDigitError ρ b digits) ∧
          entryDegreeLE S ((b+digits+1)+(b+digits+1)) ∧
          ∀ i j, gaussianMass (S i j) ≤ assignedDigitMass ρ b digits) ∧
        (∀ z, entryDegreeLE (L' z) (b+digits+1)) ∧
        (∀ z, entryDegreeLE (R' z) (b+digits+1)) ∧
        (∀ z i j, gaussianMass (L' z i j) ≤ 2*((b+digits+1 : ℕ) : ℝ)) ∧
        (∀ z i j, gaussianMass (R' z i j) ≤ 2*((b+digits+1 : ℕ) : ℝ)) ∧
        (∀ z (x : Entry s d),
          ‖assignedLeft (left z) x‖ ≤ Fintype.card State * ((2:ℝ)^digits + 1/2^b) ∧
          ‖assignedCol (R' z) b x‖ ≤ (2:ℝ)^digits + 1/2^b ∧
          (∀ i j, ‖assignedLeft (left z) x i j - assignedRow (L' z) b x i j‖ ≤ 1/2^b) ∧
          (∀ i j, ‖assignedRight (right z) x i j - assignedCol (R' z) b x i j‖ ≤ 1/2^b)) ∧
        (∀ z, ‖weight z - gaussianEval gaussianPlus N₀ 2 (q z) * (2:ℂ)^shift‖ ≤ 1/2^b) ∧
        (∀ z, (q z).natDegree ≤ N₀-shift+digits+1) ∧
        (∀ z, gaussianMass (q z) ≤ 2*((N₀-shift+digits+1 : ℕ) : ℝ)) ∧
        (∀ z, weight z = 0 → q z = 0) ∧
        (∀ j : ChainEntries s d t,
          gaussianMass (∑ z, assignedChain (c' z) (P' z) (Q' z) (q z) (L' z) (R' z) j) ≤
            assignedMassBound (fun _ : T => A) (fun _ => I) (fun _ => H) (fun _ => ρ)
              s t (fun _ => b) (fun _ => digits) (fun _ => 2*((N₀-shift+digits+1 : ℕ) : ℝ))) ∧
        ∀ (bits : ℕ) (M₀ R₀ prec D E H₀ a δ : ℝ),
          0 ≤ M₀ → 0 ≤ prec →
          (∀ z, arrayNorm (roundChain (M z) (left z) (right z)) + 1 ≤ R₀) →
          (∀ z, ‖weight z‖ ≤ (2:ℝ)^E) →
          (Fintype.card T:ℝ) ≤ (2:ℝ)^D → (t:ℝ)*R₀^(t-1) ≤ (2:ℝ)^H₀ →
          (Fintype.card State:ℝ)*((2:ℝ)^digits+1/2^b) ≤ M₀ →
          (2:ℝ)^digits+1/2^b ≤ M₀ →
          (Fintype.card State:ℝ) *
            (2^digits + ρ * ((2:ℝ)^digits * 2^digits) + assignedDigitError ρ b digits) ≤ M₀ →
          0 ≤ a → 1/(2:ℝ)^b ≤ a → assignedDigitError ρ b digits ≤ a →
          (Fintype.card State:ℝ)*a ≤ (2:ℝ)^(-(bits:ℝ)) →
          a ≤ (2:ℝ)^(-(bits:ℝ)) → 0 ≤ δ →
          ((s:ℝ)+2)*M₀^(s+1)*(2:ℝ)^(-(bits:ℝ)) ≤ δ →
          Real.sqrt (Fintype.card (Entry s d))*δ ≤ (2:ℝ)^(-prec) →
          let p := fun x : StationStreams s d t => ∑ z : T,
            assignedChain (c' z) (P' z) (Q' z) (q z) (L' z) (R' z) (streamEntries s d t x)
          frob (Zpre - u29Full N₀ p) ≤
            (2:ℝ)^(-prec+D+E+H₀) + (Fintype.card T:ℝ)*(1/2^b)*R₀^t := by
  intro T State d Endpt weight s shift
  obtain ⟨blocks,change,right,left,P,Q,hPQ,hc,hP,hQ,hr,hl,hwt,hgood,hbad,hread,hsum⟩ :=
    u29_actual_trace_round_read H I A digits ρ t B cap places good Y lift Zpre W
      hcap hB hd hWB hWd hw h
  refine ⟨blocks,change,right,left,P,Q,?_⟩
  intro M
  refine ⟨hPQ,hc,hP,hQ,hr,hl,hwt,hgood,hbad,hread,hsum,?_⟩
  obtain ⟨c',P',Q',L',R',q,hst,dl,dr,ml,mr,ep,err,dq,mq,hzero,mass⟩ :=
    u29_actual_assigned_mass H I s d A ρ t b digits N₀ B W places good lift hw hWd hN
      blocks change right left (fun z (j : Fin s) => P z j.val) (fun z (j : Fin s) => Q z j.val)
      hc hr hl (fun z j a => (hPQ z j.val a).symm)
      (fun z j a x y => (hP z j.val a x y).2) (fun z j a x y => (hQ z j.val a x y).2)
  refine ⟨c',P',Q',L',R',q,hst,dl,dr,ml,mr,ep,err,dq,mq,hzero,mass,?_⟩
  intro bits M₀ R₀ prec D E H₀ a δ hm hp ht hwgt hb hh ha hy hs hr₀ he hstep hwidth hu hd₀ hbudget hδ p
  refine fullRound29 N₀ b hN (fun z => roundChain (M z) (left z) (right z)) weight
    (fun z => assignedStation (c' z) (P' z) (Q' z)) L' R' q Zpre R₀ prec D E H₀
    hp ht hwgt hb hh hsum err ?_
  intro z
  refine localRound29 (bits:=bits) (M z)
    (fun w j => (assignedStation (c' z) (P' z) (Q' z) w j).map
      (gaussianEval gaussianPlus (b+b) 2))
    (left z) ((L' z).map (gaussianEval gaussianPlus b 2))
    (right z) ((R' z).map (gaussianEval gaussianPlus b 2))
    M₀ a δ prec hm hr₀ hwidth hu hd₀ hbudget hδ ?_ ?_
  · intro j
    exact ⟨(ep z j).1.trans ha,(ep z j).2.1.trans hy,
      fun x y => ((ep z j).2.2.1 x y).trans he,
      fun x y => ((ep z j).2.2.2 x y).trans he⟩
  · intro w j hj
    have hloc := hst z w j hj
    have same : M z w j = assignedBlocks (repeatedInput I (blocks z j (w ⟨j,hj⟩))) +
        change z j (w ⟨j,hj⟩) := by
      simp only [M,chainLetter,dif_pos hj,hPQ]
    rw [same]
    exact ⟨hloc.1.trans hs,hloc.2.1.trans hs,fun x y => (hloc.2.2.1 x y).trans hstep⟩

#print axioms u29_untruncated_trace_error
end
end Q484.Unnumbered20
