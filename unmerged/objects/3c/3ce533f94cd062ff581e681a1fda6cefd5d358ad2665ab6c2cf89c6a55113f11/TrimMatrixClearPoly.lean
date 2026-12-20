import Q484.MixedFull.TrimMatrixClear
import Q484.MixedFull.ProductJetScalar
import Q484.MixedFull.TrimEnvelope
namespace Q484.Mixed
open Q484.MovingCompare Q484.Division
open Q484.Local Q484.Smooth NumberField IsDedekindDomain
open scoped NumberField Classical

set_option maxHeartbeats 4200000 in
theorem commonPolynomialClear {V F I D S : Type} [Fintype S] [Field F] [NumberField F]
    [AddCommGroup I] [DecidableEq D] [Fintype D] [Fintype I] [DecidableEq I] [Nonempty I]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (recvHeight : ℝ)
    (fw : complexBallApproximation F)
    (sample : Finset I) (hs : sample.Nonempty) (p B c : ℕ) (hp : p^2 ≤ sample.card)
    (R : ℝ) (hr : 0 ≤ R) (hp' : R^31 ≤ (p:ℝ))
    (bad : FinitePlace F → Finset I) (bad' : InfinitePlace F → Finset I)
    (hf : ∀ l x, (sample.filter fun y => x+y ∈ bad l).card ≤ c)
    (ha : ∀ l x, (sample.filter fun y => x+y ∈ bad' l).card ≤ c)
    (H : ℝ) (hh : 0 ≤ H) (hb : ballThreshold F + sample.card * H ≤ B * Real.log 2)
    (raw : S → Matrix (D × I) (D × I) (MvPolynomial V F))
    (hrow : ∀ i, jointEnvelope (K := F) (fun z => ∃ u k r m, (raw u (k,i) (r,i)).coeff m = z) H)
    (b : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (block : ∀ u (i j : D × I), i.2 ≠ j.2 → raw u i j = 0)
    (reg : ∀ (l : FinitePlace F) u i, i ∉ bad l → ∀ k r m,
      l ((raw u (k,i) (r,i)).coeff m) ≤ (2 : ℝ) ^ b l)
    (reg' : ∀ (l : InfinitePlace F) u i, i ∉ bad' l → ∀ k r m,
      ‖l.embedding ((raw u (k,i) (r,i)).coeff m)‖ ≤ (2 : ℝ) ^ aa l)
    (A Hbudget : ℝ) (hA : 0 ≤ A)
    (hcst : 1 + c * (((sample.card : ℝ)+1)^c * (((sample.card : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ A)
    (hb₀ : ∀ w, 0 ≤ b w) (haa : ∀ w, 0 ≤ aa w)
    (hbudget : ∀ q, coefficientCost q b aa ≤ Hbudget)
    (hrate : ∀ v : ↥(primesOverFinset place (𝓞 F)), b (FinitePlace.mk (vPrime (NeZero.ne place) v)) ≤
        receivingCost q recvHeight (FinitePlace.mk (vPrime (NeZero.ne place) v)))
    (aMax : ℝ) (hmax : ∀ v, aa v ≤ aMax) :
    let T := sample.card
    let height := (B + Hbudget + Real.log ((T.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2
    ∃ U : Matrix (D × I) (D × I) F,
      ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card (D × I) : ℝ) * (2 * (c:ℝ)) ∧
      jointEnvelope (fun z => ∃ j k, U j k = z) height ∧
      jointEnvelope (fun z => ∃ i j k m, ((raw i * U.map (MvPolynomial.C : F →+* MvPolynomial V F)) j k).coeff m = z) height ∧
      (∀ v i j k m, ‖algebraMap F (receiveField F q place v) (((raw i * U.map (MvPolynomial.C : F →+* MvPolynomial V F)) j k).coeff m)‖ ≤
        max ((2 : ℝ)^B) ((2 : ℝ)^recvHeight * (T.factorial : ℝ)^c)) ∧
      (∀ (τ : F →+* ℂ) i j k m, ‖τ (((raw i * U.map (MvPolynomial.C : F →+* MvPolynomial V F)) j k).coeff m)‖ ≤
        (2:ℝ)^aMax + c * (((T:ℝ)+1)^c * ((2:ℝ)^aMax * ((T:ℝ)+1)^c + 1))) := by
  intro T height
  let Z := fun w : S × ↥(jetSupport raw) => (raw w.1).map (fun q => q.coeff w.2.val)
  have row (i : I) : jointEnvelope (K := F) (fun z => ∃ w k r, Z w (k,i) (r,i) = z) H :=
    jetScalar_row raw i (hrow i)
  obtain ⟨U,rank,envU,env,fin,arch⟩ := commonPhysicalClear q place recvHeight fw sample hs p B c hp R hr hp'
    bad bad' hf ha H hh hb Z row b aa
    (fun w i j hij => jetScalar_block raw block w i.swap j.swap hij)
    (fun l w i hi k r => reg l w.1 i hi k r w.2.val)
    (fun l w i hi k r => reg' l w.1 i hi k r w.2.val)
    A Hbudget hA hcst hb₀ haa hbudget hrate aMax hmax
  have eqn (u : S) (i j : D × I) (m : V →₀ ℕ) :
      ((raw u * U.map (MvPolynomial.C : F →+* MvPolynomial V F)) i j).coeff m = 0 ∨
      ∃ w, ((raw u * U.map (MvPolynomial.C : F →+* MvPolynomial V F)) i j).coeff m = (Z w * U) i j := by
    rw [trimCoefficient]
    by_cases hm : m ∈ jetSupport raw
    · exact Or.inr ⟨(u,⟨m,hm⟩),rfl⟩
    left
    refine Finset.sum_eq_zero fun k _ => ?_
    have hc : (raw u i k).coeff m = 0 := by
      by_contra hn
      apply hm
      exact Finset.mem_biUnion.mpr ⟨u,Finset.mem_univ _, Finset.mem_biUnion.mpr
        ⟨i,Finset.mem_univ _, Finset.mem_biUnion.mpr
          ⟨k,Finset.mem_univ _,MvPolynomial.mem_support_iff.mpr hn⟩⟩⟩
    rw [hc, zero_mul]
  refine ⟨U,rank,envU,?_,?_,?_⟩
  · obtain ⟨f,a,hf',ha',cf,ca,cost⟩ := env
    refine ⟨f,a,hf',ha',?_,?_,cost⟩
    · rintro v z ⟨u,i,j,m,rfl⟩
      rcases eqn u i j m with h | ⟨w,h⟩
      · rw [h,map_zero]; exact (Real.exp_pos _).le
      exact cf v _ ⟨w,i,j,h.symm⟩
    · rintro v z ⟨u,i,j,m,rfl⟩
      rcases eqn u i j m with h | ⟨w,h⟩
      · rw [h,map_zero,norm_zero]; exact (Real.exp_pos _).le
      exact ca v _ ⟨w,i,j,h.symm⟩
  · intro v u i j m
    rcases eqn u i j m with h | ⟨w,h⟩
    · rw [h,map_zero,norm_zero]; positivity
    rw [h]
    exact fin v w i j
  · intro τ u i j m
    rcases eqn u i j m with h | ⟨w,h⟩
    · rw [h,map_zero,norm_zero]; positivity
    rw [h]
    exact arch τ w i j

#print axioms commonPolynomialClear
end Q484.Mixed

