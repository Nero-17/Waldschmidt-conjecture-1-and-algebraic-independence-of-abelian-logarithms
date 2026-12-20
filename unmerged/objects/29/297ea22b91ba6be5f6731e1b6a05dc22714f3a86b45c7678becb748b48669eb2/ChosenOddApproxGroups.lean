import Q484.HeightFull.ChosenOddApproxCost
import Q484.HeightFull.ChosenOddApproxBound
import Q484.MovingCompare.GroupedLettersBounds
import Q484.Local.LetterGroupCostsBounds
import Q484.Local.ScalarLetterCostsBounds
import Q484.Local.SynchronousLettersBounds
namespace Q484.MovingCompare
open Q484.Local Q484.Smooth NumberField IsDedekindDomain MvPolynomial
open scoped NumberField

set_option maxHeartbeats 2400000 in
theorem odd_grouped_letters_bounds {F G I D V S : Type} [Field F] [NumberField F]
    [DecidableEq G] [Fintype G] [DecidableEq D] [Fintype D] [Fintype I] [DecidableEq I]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (hunit : ¬ q ∣ ℓ)
    (fw : complexBallApproximation F)
    (t : G → ℕ) (T B c : ℕ) (ht : ∀ g, t g ≤ T)
    (r : G → Finset (FinitePlace F))
    (bad : ∀ g, FinitePlace F → Finset (Fin (t g)))
    (bad' : ∀ g, InfinitePlace F → Finset (Fin (t g)))
    (Mf : G → FinitePlace F → ℝ) (Ma : G → InfinitePlace F → ℝ)
    (f : ∀ g, Fin (t g) → FinitePlace F → ℝ) (a : ∀ g, Fin (t g) → InfinitePlace F → ℝ)
    (H : ℝ) (hh : 0 ≤ H)
    (hc : ∀ g l, (bad g l).card ≤ c)
    (hs : ∀ g l, l ∉ r g → bad g l = ∅)
    (htwo : ∀ g (l : FinitePlace F), l ∉ r g → l ((ℓ : F)^B) = 1)
    (hone : ∀ g l, l ∉ r g → Mf g l = 1)
    (hval : ∀ g (l : FinitePlace F), l ∈ r g → ∃ x : F, x ≠ 0 ∧ l x = Mf g l)
    (hm : ∀ g l, 1 ≤ Mf g l) (hm' : ∀ g l, 0 < Ma g l)
    (hf : ∀ g l, l ∈ r g → Real.log (Mf g l) ≤ ∑ i, f g i l)
    (ha : ∀ g l, Real.log (Ma g l) ≤ ∑ i, a g i l)
    (hrow : ∀ g i, coefficientCost (r g) (f g i) (a g i) ≤ H)
    (hb : ballThreshold F + T * H ≤ B * Real.log 2)
    (idx : I ≃ Σ g, Fin (t g) × D)
    (raw : S → ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) (MvPolynomial V F))
    (b : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (hcinf : ∀ g l, (bad' g l).card ≤ c)
    (block : ∀ g u (i j : Fin (t g) × D), i.1 ≠ j.1 → raw u g i j = 0)
    (full : ∀ g (l : FinitePlace F) u d i k r, l ((raw u g (i,k) (i,r)).coeff d) ≤ Mf g l)
    (reg : ∀ g (l : FinitePlace F) u d i, i ∉ bad g l → ∀ k r,
      l ((raw u g (i,k) (i,r)).coeff d) ≤ (2 : ℝ) ^ b l)
    (full' : ∀ g (l : InfinitePlace F) u d i k r,
      ‖l.embedding ((raw u g (i,k) (i,r)).coeff d)‖ ≤ Ma g l)
    (reg' : ∀ g (l : InfinitePlace F) u d i, i ∉ bad' g l → ∀ k r,
      ‖l.embedding ((raw u g (i,k) (i,r)).coeff d)‖ ≤ (2 : ℝ) ^ aa l)
    (A Hbudget : ℝ) (hA : 0 ≤ A)
    (hcst : 1 + c * (((T : ℝ)+1)^c * (((T : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ A)
    (hb₀ : ∀ w, 0 ≤ b w) (haa : ∀ w, 0 ≤ aa w)
    (hbudget : ∀ q, coefficientCost q b aa ≤ Hbudget)
    (aMax : ℝ) (hmax : ∀ v, aa v ≤ aMax)
    {Ξ : Type} (letter : Ξ → S) (degree : Ξ → V →₀ ℕ) :
    let Z := fun i => (sumGrid idx (raw (letter i))).map (fun p => p.coeff (degree i))
    let height := ((B:ℝ)*Real.log ℓ / Real.log 2 + Hbudget + Real.log ((T.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2
    ∃ U : Matrix I I F, (1 - U).rank ≤ (∑ _g : G, c * Fintype.card D) ∧
      (∀ v i j, ‖algebraMap F (Q484.Division.receiveField F q place v) (U i j)‖ ≤ (T.factorial:ℝ)^c) ∧
      jointEnvelope (fun z => ∃ i j k, (Z i * U) j k = z) height ∧
      (∀ (w : FinitePlace F) i j k, w ((Z i * U) j k) ≤
        max (w ((ℓ : F)^B))⁻¹ ((2:ℝ)^b w * (w ((T.factorial : F)^c))⁻¹)) ∧
      (∀ (w : InfinitePlace F) i j k, ‖w.embedding ((Z i * U) j k)‖ ≤
        (2:ℝ)^aa w + c * (((T:ℝ)+1)^c * ((2:ℝ)^aa w * ((T:ℝ)+1)^c + 1))) ∧
      ∃ J : Ideal (𝓞 F), J ≠ ⊥ ∧ normalizedLogNorm J ≤ height ∧
      (∀ i j k, IdealClears J ((Z i * U) j k)) ∧
      ∀ {n l length : ℕ} {x budget bound : ℝ} (digits : Fin (n*l) × Bool → ℤ → List Ξ),
        (∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → (digits t u).length ≤ length) →
        ((Fintype.card I : ℝ) * ((2:ℝ)^aMax + c * (((T:ℝ)+1)^c * ((2:ℝ)^aMax * ((T:ℝ)+1)^c + 1))) + 1)^length ≤ bound →
        (length : ℝ) * height ≤ budget * Real.log 2 →
        Nonempty (WordSize (n := n) (l := l) x (fun i => Z i * U) digits budget bound) := by
  intro Z height
  have chooseOne (g : G) := chosenCommonBudget ℓ hℓ fw.real (r g) (bad g) (bad' g) (Mf g) (Ma g) B c (t g * H)
    (hs g) (htwo g) (hone g) (hval g) (hm' g) (fun l => zero_lt_one.trans_le (hm g l))
    (markedRowCost (r g) (f g) (a g) (Mf g) (Ma g) H (hf g) (ha g) (hrow g))
    ((add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ht g)) hh) _).trans hb)
  choose L hv hv' using chooseOne
  let U := sumGrid idx (fun g => reindexedCorrection (Equiv.refl _) (L g))
  have hrank := group_correction_rank idx L
  obtain ⟨hu,hl⟩ := group_arch_bounds t T c ht bad' hcinf
  have hx : 0 ≤ ((T : ℝ)+1)^c := by positivity
  obtain ⟨hfinite,hinfinite⟩ := odd_grouped_height ℓ idx L raw B T b aa _ _ hx hx ht bad bad' Mf Ma
    (fun g l => zero_lt_one.trans_le (hm g l)) hm' hc hcinf hu hl hv hv'
    block full reg full' reg'
  have env := odd_corrected_family_envelope ℓ (by omega) (fun u => sumGrid idx (raw u)) (fun _ => U)
    B T c b aa _ _ A Hbudget hx hA hcst hb₀ haa hbudget hfinite hinfinite
  have hz : jointEnvelope (fun z => ∃ i j k, (Z i * U) j k = z) height := by
    obtain ⟨ff,aa₀,hf₀,ha₀,hf₁,ha₁,hc₁⟩ := env
    have incl : ∀ z, (∃ i j k, (Z i * U) j k = z) →
        ∃ v i j d, ((sumGrid idx (raw v) * U.map C : Matrix I I (MvPolynomial V F)) i j).coeff d = z := by
      rintro _ ⟨i,j,k,rfl⟩
      refine ⟨letter i,j,k,degree i,?_⟩
      have hmul (p : MvPolynomial V F) (u : F) :
          (p * C u).coeff (degree i) = p.coeff (degree i) * u := by
        rw [mul_comm, coeff_C_mul, mul_comm]
      simp only [Z, Matrix.mul_apply, Matrix.map_apply, MvPolynomial.coeff_sum, hmul]
    exact ⟨ff,aa₀,hf₀,ha₀,fun l z h => hf₁ l z (incl z h),fun l z h => ha₁ l z (incl z h),hc₁⟩
  obtain ⟨J,hJ,hcost,hclear⟩ := hz.ideal
  refine ⟨U,hrank,(fun v => Q484.Signed.chosen_odd_T_bound idx L bad Mf ht hc hm hv q place v hunit),hz,(fun w i j k => hfinite w (letter i) j k (degree i)),
    (fun w i j k => hinfinite w (letter i) j k (degree i)),J,hJ,hcost,
    (fun i j k => hclear _ ⟨i,j,k,rfl⟩),?_⟩
  intro n l length x budget bound digits hlen hbound hlog
  refine ⟨⟨J,hJ,length,((2:ℝ)^aMax + c * (((T:ℝ)+1)^c * ((2:ℝ)^aMax * ((T:ℝ)+1)^c + 1))),by positivity,hlen,?_,?_,hbound,?_⟩⟩
  · exact fun _ _ _ i _ j k => hclear _ ⟨i,j,k,rfl⟩
  · intro _ _ _ i _ σ j k
    have he := hinfinite (InfinitePlace.mk σ) (letter i) j k (degree i)
    rw [InfinitePlace.norm_embedding_eq] at he
    refine he.trans ?_
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (hmax (InfinitePlace.mk σ))
    gcongr
  · exact (mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg length)).trans hlog

end Q484.MovingCompare

namespace Q484.Local
open Q484.MovingCompare Q484.Smooth NumberField IsDedekindDomain MvPolynomial
open scoped NumberField

set_option maxHeartbeats 2400000 in
theorem odd_letterGroupCostsBounds {F G I D V S : Type} [Fintype S] [Field F] [NumberField F]
    [DecidableEq G] [Fintype G] [DecidableEq D] [Fintype D] [Fintype I] [DecidableEq I]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (hunit : ¬ q ∣ ℓ)
    (fw : complexBallApproximation F)
    (t : G → ℕ) (T B c : ℕ) (ht : ∀ g, t g ≤ T)
    (bad : ∀ g, FinitePlace F → Finset (Fin (t g)))
    (bad' : ∀ g, InfinitePlace F → Finset (Fin (t g)))
    (H : ℝ) (hh : 0 ≤ H)
    (hc : ∀ g l, (bad g l).card ≤ c)
    (hb : ballThreshold F + T * H ≤ B * Real.log 2)
    (idx : I ≃ Σ g, Fin (t g) × D)
    (raw : S → ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) (MvPolynomial V F))
    (hrow : ∀ g i, jointEnvelope (K := F)
      (fun z => ∃ u k r d, (raw u g (i,k) (i,r)).coeff d = z) H)
    (b : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (hcinf : ∀ g l, (bad' g l).card ≤ c)
    (block : ∀ g u (i j : Fin (t g) × D), i.1 ≠ j.1 → raw u g i j = 0)
    (reg : ∀ g (l : FinitePlace F) u d i, i ∉ bad g l → ∀ k r,
      l ((raw u g (i,k) (i,r)).coeff d) ≤ (2 : ℝ) ^ b l)
    (reg' : ∀ g (l : InfinitePlace F) u d i, i ∉ bad' g l → ∀ k r,
      ‖l.embedding ((raw u g (i,k) (i,r)).coeff d)‖ ≤ (2 : ℝ) ^ aa l)
    (A Hbudget : ℝ) (hA : 0 ≤ A)
    (hcst : 1 + c * (((T : ℝ)+1)^c * (((T : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ A)
    (hb₀ : ∀ w, 0 ≤ b w) (haa : ∀ w, 0 ≤ aa w)
    (hbudget : ∀ q, coefficientCost q b aa ≤ Hbudget)
    (aMax : ℝ) (hmax : ∀ v, aa v ≤ aMax)
    {Ξ : Type} (letter : Ξ → S) (degree : Ξ → V →₀ ℕ) :
    let Z := fun i => (sumGrid idx (raw (letter i))).map (fun p => p.coeff (degree i))
    let height := ((B:ℝ)*Real.log ℓ / Real.log 2 + Hbudget + Real.log ((T.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2
    ∃ U : Matrix I I F, (1 - U).rank ≤ (∑ _g : G, c * Fintype.card D) ∧
      (∀ v i j, ‖algebraMap F (Q484.Division.receiveField F q place v) (U i j)‖ ≤ (T.factorial:ℝ)^c) ∧
      jointEnvelope (fun z => ∃ i j k, (Z i * U) j k = z) height ∧
      (∀ (w : FinitePlace F) i j k, w ((Z i * U) j k) ≤
        max (w ((ℓ : F)^B))⁻¹ ((2:ℝ)^b w * (w ((T.factorial : F)^c))⁻¹)) ∧
      (∀ (w : InfinitePlace F) i j k, ‖w.embedding ((Z i * U) j k)‖ ≤
        (2:ℝ)^aa w + c * (((T:ℝ)+1)^c * ((2:ℝ)^aa w * ((T:ℝ)+1)^c + 1))) ∧
      ∃ J : Ideal (𝓞 F), J ≠ ⊥ ∧ normalizedLogNorm J ≤ height ∧
      (∀ i j k, IdealClears J ((Z i * U) j k)) ∧
      ∀ {n l length : ℕ} {x budget bound : ℝ} (digits : Fin (n*l) × Bool → ℤ → List Ξ),
        (∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → (digits t u).length ≤ length) →
        ((Fintype.card I : ℝ) * ((2:ℝ)^aMax + c * (((T:ℝ)+1)^c * ((2:ℝ)^aMax * ((T:ℝ)+1)^c + 1))) + 1)^length ≤ bound →
        (length : ℝ) * height ≤ budget * Real.log 2 →
        Nonempty (WordSize (n := n) (l := l) x (fun i => Z i * U) digits budget bound) := by
  let arr := fun g (u : S) => raw u g
  choose r badf hcf hs htwo hone hreg using
    (fun g => odd_waveSupport ℓ (by omega) (arr g) B c b hb₀ (bad g) (hc g) (reg g))
  exact odd_grouped_letters_bounds q place ℓ hℓ hunit fw t T B c ht r badf bad'
    (fun g => waveMf (arr g)) (fun g => waveMa (arr g))
    (fun g => waveF (arr g)) (fun g => waveA (arr g)) H hh hcf hs htwo hone
    (fun g l _ => rowMf_value (waveSamples (arr g)) l)
    (fun g l => rowMaximum_one (waveSamples (arr g)) l)
    (fun g l => zero_lt_one.trans_le (rowMaximum_one (waveSamples (arr g)) l))
    (fun g l _ => wave_hf (arr g) l) (fun g => wave_ha (arr g))
    (fun g i => waveRowCost (arr g) i H (hrow g i) (r g)) hb idx raw b aa hcinf block
    (fun g => wave_full_f (arr g)) hreg (fun g => wave_full_a (arr g)) reg'
    A Hbudget hA hcst hb₀ haa hbudget aMax hmax letter degree

end Q484.Local

namespace Q484.MovingCompare
open Q484.Local Q484.Smooth NumberField IsDedekindDomain MvPolynomial
open scoped NumberField

set_option maxHeartbeats 2400000 in
theorem odd_scalar_letter_costs_bounds {F G I D S : Type} [Fintype S] [Field F] [NumberField F]
    [DecidableEq G] [Fintype G] [DecidableEq D] [Fintype D] [Fintype I] [DecidableEq I]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (hunit : ¬ q ∣ ℓ)
    (fw : complexBallApproximation F)
    (t : G → ℕ) (T B c : ℕ) (ht : ∀ g, t g ≤ T)
    (bad : ∀ g, FinitePlace F → Finset (Fin (t g)))
    (bad' : ∀ g, InfinitePlace F → Finset (Fin (t g)))
    (H : ℝ) (hh : 0 ≤ H)
    (hc : ∀ g l, (bad g l).card ≤ c)
    (hb : ballThreshold F + T * H ≤ B * Real.log 2)
    (idx : I ≃ Σ g, Fin (t g) × D)
    (raw : S → ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) F)
    (hrow : ∀ g i, jointEnvelope (K := F) (fun z => ∃ u k r, raw u g (i,k) (i,r) = z) H)
    (b : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (hcinf : ∀ g l, (bad' g l).card ≤ c)
    (block : ∀ g u (i j : Fin (t g) × D), i.1 ≠ j.1 → raw u g i j = 0)
    (reg : ∀ g (l : FinitePlace F) u i, i ∉ bad g l → ∀ k r,
      l (raw u g (i,k) (i,r)) ≤ (2 : ℝ) ^ b l)
    (reg' : ∀ g (l : InfinitePlace F) u i, i ∉ bad' g l → ∀ k r,
      ‖l.embedding (raw u g (i,k) (i,r))‖ ≤ (2 : ℝ) ^ aa l)
    (A Hbudget : ℝ) (hA : 0 ≤ A)
    (hcst : 1 + c * (((T : ℝ)+1)^c * (((T : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ A)
    (hb₀ : ∀ w, 0 ≤ b w) (haa : ∀ w, 0 ≤ aa w)
    (hbudget : ∀ q, coefficientCost q b aa ≤ Hbudget)
    (aMax : ℝ) (hmax : ∀ v, aa v ≤ aMax) :
    let Z := fun i => sumGrid idx (raw i)
    let height := ((B:ℝ)*Real.log ℓ / Real.log 2 + Hbudget + Real.log ((T.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2
    ∃ U : Matrix I I F, (1 - U).rank ≤ (∑ _g : G, c * Fintype.card D) ∧
      (∀ v i j, ‖algebraMap F (Q484.Division.receiveField F q place v) (U i j)‖ ≤ (T.factorial:ℝ)^c) ∧
      jointEnvelope (fun z => ∃ i j k, (Z i * U) j k = z) height ∧
      (∀ (w : FinitePlace F) i j k, w ((Z i * U) j k) ≤
        max (w ((ℓ : F)^B))⁻¹ ((2:ℝ)^b w * (w ((T.factorial : F)^c))⁻¹)) ∧
      (∀ (w : InfinitePlace F) i j k, ‖w.embedding ((Z i * U) j k)‖ ≤
        (2:ℝ)^aa w + c * (((T:ℝ)+1)^c * ((2:ℝ)^aa w * ((T:ℝ)+1)^c + 1))) ∧
      ∃ J : Ideal (𝓞 F), J ≠ ⊥ ∧ normalizedLogNorm J ≤ height ∧
      (∀ i j k, IdealClears J ((Z i * U) j k)) ∧
      ∀ {n l length : ℕ} {x budget bound : ℝ} (digits : Fin (n*l) × Bool → ℤ → List S),
        (∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → (digits t u).length ≤ length) →
        ((Fintype.card I : ℝ) * ((2:ℝ)^aMax + c * (((T:ℝ)+1)^c * ((2:ℝ)^aMax * ((T:ℝ)+1)^c + 1))) + 1)^length ≤ bound →
        (length : ℝ) * height ≤ budget * Real.log 2 →
        Nonempty (WordSize (n := n) (l := l) x (fun i => Z i * U) digits budget bound) := by
  let P := fun u g => (raw u g).map (C : F →+* MvPolynomial Empty F)
  have hc₀ (z : F) (d : Empty →₀ ℕ) : (C z).coeff d = z := by
    have hd : d = 0 := by ext i; exact Empty.elim i
    rw [hd]
    simp
  have hz : (fun u : S => (sumGrid idx (P (id u))).map
      (fun p => p.coeff (0 : Empty →₀ ℕ))) = fun u => sumGrid idx (raw u) := by
    funext u
    rw [sumGrid_map idx (P (id u)) (fun p => p.coeff (0 : Empty →₀ ℕ)) (by simp)]
    apply congrArg (sumGrid idx)
    funext g
    ext i j
    exact hc₀ _ _
  have hrow' : ∀ g i, jointEnvelope (K := F)
      (fun z => ∃ u k r d, (P u g (i,k) (i,r)).coeff d = z) H := by
    intro g i
    convert hrow g i using 1
    funext z
    apply propext
    constructor
    · rintro ⟨u,k,r,d,h⟩
      exact ⟨u,k,r,by simpa only [P, Matrix.map_apply, hc₀] using h⟩
    · rintro ⟨u,k,r,h⟩
      exact ⟨u,k,r,0,by simpa only [P, Matrix.map_apply, hc₀] using h⟩
  have result := odd_letterGroupCostsBounds q place ℓ hℓ hunit fw t T B c ht bad bad' H hh hc hb idx P hrow' b aa hcinf
    (fun g u i j h => by simp [P, block g u i j h])
    (fun g l u d i h k r => by simpa only [P, Matrix.map_apply, hc₀] using reg g l u i h k r)
    (fun g l u d i h k r => by simpa only [P, Matrix.map_apply, hc₀] using reg' g l u i h k r)
    A Hbudget hA hcst hb₀ haa hbudget aMax hmax id (fun _ => (0 : Empty →₀ ℕ))
  rw [hz] at result
  exact result

end Q484.MovingCompare



namespace Q484.MovingCompare
open Q484.Local Q484.Smooth NumberField IsDedekindDomain
open scoped NumberField Classical

set_option maxHeartbeats 4200000 in
theorem odd_synchronous_letters_bounds {F I D S : Type} [Fintype S] [Field F] [NumberField F]
    [AddCommGroup I] [DecidableEq D] [Fintype D] [Fintype I] [DecidableEq I] [Nonempty I]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (hunit : ¬ q ∣ ℓ)
    (fw : complexBallApproximation F)
    (sample : Finset I) (hs : sample.Nonempty) (p B c : ℕ) (hp : p^2 ≤ sample.card)
    (R : ℝ) (hr : 0 ≤ R) (hp' : R^31 ≤ (p:ℝ))
    (bad : FinitePlace F → Finset I) (bad' : InfinitePlace F → Finset I)
    (hf : ∀ l x, (sample.filter fun y => x+y ∈ bad l).card ≤ c)
    (ha : ∀ l x, (sample.filter fun y => x+y ∈ bad' l).card ≤ c)
    (H : ℝ) (hh : 0 ≤ H) (hb : ballThreshold F + sample.card * H ≤ B * Real.log 2)
    (raw : S → Matrix (I × D) (I × D) F)
    (hrow : ∀ i, jointEnvelope (K := F) (fun z => ∃ u k r, raw u (i,k) (i,r) = z) H)
    (b : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (block : ∀ u (i j : I × D), i.1 ≠ j.1 → raw u i j = 0)
    (reg : ∀ (l : FinitePlace F) u i, i ∉ bad l → ∀ k r,
      l (raw u (i,k) (i,r)) ≤ (2 : ℝ) ^ b l)
    (reg' : ∀ (l : InfinitePlace F) u i, i ∉ bad' l → ∀ k r,
      ‖l.embedding (raw u (i,k) (i,r))‖ ≤ (2 : ℝ) ^ aa l)
    (A Hbudget : ℝ) (hA : 0 ≤ A)
    (hcst : 1 + c * (((sample.card : ℝ)+1)^c * (((sample.card : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ A)
    (hb₀ : ∀ w, 0 ≤ b w) (haa : ∀ w, 0 ≤ aa w)
    (hbudget : ∀ q, coefficientCost q b aa ≤ Hbudget)
    (aMax : ℝ) (hmax : ∀ v, aa v ≤ aMax) :
    let T := sample.card
    let height := ((B:ℝ)*Real.log ℓ / Real.log 2 + Hbudget + Real.log ((T.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2
    ∃ U : Matrix (I × D) (I × D) F,
      ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card (I × D) : ℝ) * (2 * (c:ℝ)) ∧
      (∀ v i j, ‖algebraMap F (Q484.Division.receiveField F q place v) (U i j)‖ ≤ (T.factorial:ℝ)^c) ∧
      jointEnvelope (fun z => ∃ i j k, (raw i * U) j k = z) height ∧
      (∀ (w : FinitePlace F) i j k, w ((raw i * U) j k) ≤
        max (w ((ℓ : F)^B))⁻¹ ((2:ℝ)^b w * (w ((T.factorial : F)^c))⁻¹)) ∧
      (∀ (w : InfinitePlace F) i j k, ‖w.embedding ((raw i * U) j k)‖ ≤
        (2:ℝ)^aa w + c * (((T:ℝ)+1)^c * ((2:ℝ)^aa w * ((T:ℝ)+1)^c + 1))) ∧
      ∃ J : Ideal (𝓞 F), J ≠ ⊥ ∧ normalizedLogNorm J ≤ height ∧
      (∀ i j k, IdealClears J ((raw i * U) j k)) ∧
      ∀ {n l length : ℕ} {x budget bound : ℝ} (digits : Fin (n*l) × Bool → ℤ → List S),
        (∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → (digits t u).length ≤ length) →
        ((Fintype.card (I × D) : ℝ) * ((2:ℝ)^aMax + c * (((T:ℝ)+1)^c * ((2:ℝ)^aMax * ((T:ℝ)+1)^c + 1))) + 1)^length ≤ bound →
        (length : ℝ) * height ≤ budget * Real.log 2 →
        Nonempty (WordSize (n := n) (l := l) x (fun i => raw i * U) digits budget bound) := by
  intro T height
  obtain ⟨rem,blocks,e,_,hsize,hwidth,E,E',he,he',_,hi,hi'⟩ :=
    synchronousGroups sample hs p c hp bad bad' hf ha
  have result := odd_scalar_letter_costs_bounds q place ℓ hℓ hunit fw (greedyWidth rem blocks) T B c hwidth E E' H hh he hb
    (gridBlockIndex e D) (fun u => gridBlockRestrict e (raw u))
    (fun g i => hrow (e.symm ⟨g,i⟩)) b aa he'
    (fun g u i j hij => block u (e.symm ⟨g,i.1⟩,i.2) (e.symm ⟨g,j.1⟩,j.2) (fun h => hij (by
      have eq : (⟨g,i.1⟩ : Σ g, Fin (greedyWidth rem blocks g)) = ⟨g,j.1⟩ := e.symm.injective h
      simpa using eq)))
    (fun g l u i hn => reg l u (e.symm ⟨g,i⟩) (fun h => hn ((hi g l i).mpr h)))
    (fun g l u i hn => reg' l u (e.symm ⟨g,i⟩) (fun h => hn ((hi' g l i).mpr h)))
    A Hbudget hA hcst hb₀ haa hbudget aMax hmax
  rw [synchronousGrid e raw block] at result
  obtain ⟨U,hU,hT,env,hfin,hinf,J,hJ,cost,clear,words⟩ := result
  refine ⟨U,?_,hT,env,hfin,hinf,J,hJ,cost,clear,words⟩
  rw [Fintype.card_prod]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hU) (pow_nonneg hr 31)).trans
    (correction_budget (G := ↥blocks ⊕ ↥rem) (D := D) (c := c) R hp' (by simpa using hsize))

end Q484.MovingCompare

