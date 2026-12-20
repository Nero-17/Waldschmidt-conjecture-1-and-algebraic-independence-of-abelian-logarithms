import Q484.MixedFull.CommonPolynomial
import Q484.MixedFull.ProductJetBlocks
import Q484.MixedFull.ProductJetEnvelope
namespace Q484.Mixed
open Q484.MovingCompare Q484.Division
open Q484.Local Q484.Smooth NumberField IsDedekindDomain
open scoped NumberField Classical
set_option maxHeartbeats 4400000

private theorem jetCases {I R : Type} [DecidableEq I] [Zero R] {d J : ℕ}
    (a : I → (Fin d → ℕ) → R) (y : I) (k r : JetIndex d J) :
    productJet J a (k,y) (r,y) = 0 ∨
    ∃ n, (∑ i, n i) ≤ J ∧ productJet J a (k,y) (r,y) = a y n := by
  rw [productJet_blockDiagonal, Matrix.blockDiagonal_apply]
  simp only [if_true, Matrix.of_apply]
  split
  · exact Or.inr ⟨k.val-r.val,(Finset.sum_le_sum (fun i _ => Nat.sub_le (k.val i) (r.val i))).trans k.property.le,rfl⟩
  exact Or.inl rfl

theorem commonPhysicalJet {F I S : Type} [Fintype S] [Field F] [NumberField F]
    [AddCommGroup I] {d J : ℕ} [Fintype I] [DecidableEq I] [Nonempty I]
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
    (a : S → I → (Fin d → ℕ) → F)
    (hrow : ∀ i, jointEnvelope (K := F) (fun z => ∃ u k, (∑ j, k j) ≤ J ∧ a u i k = z) H)
    (b : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (reg : ∀ (l : FinitePlace F) u i, i ∉ bad l → ∀ k, (∑ j, k j) ≤ J →
      l (a u i k) ≤ (2 : ℝ) ^ b l)
    (reg' : ∀ (l : InfinitePlace F) u i, i ∉ bad' l → ∀ k, (∑ j, k j) ≤ J →
      ‖l.embedding (a u i k)‖ ≤ (2 : ℝ) ^ aa l)
    (A Hbudget : ℝ) (hA : 0 ≤ A)
    (hcst : 1 + c * (((sample.card : ℝ)+1)^c * (((sample.card : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ A)
    (hb₀ : ∀ w, 0 ≤ b w) (haa : ∀ w, 0 ≤ aa w)
    (hbudget : ∀ q, coefficientCost q b aa ≤ Hbudget)
    (hrate : ∀ v : ↥(primesOverFinset place (𝓞 F)), b (FinitePlace.mk (vPrime (NeZero.ne place) v)) ≤
        receivingCost q recvHeight (FinitePlace.mk (vPrime (NeZero.ne place) v)))
    (aMax : ℝ) (hmax : ∀ v, aa v ≤ aMax) :
    let raw := fun u => productJet J (a u)
    let T := sample.card
    let height := (B + Hbudget + Real.log ((T.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2
    ∃ U : Matrix (JetIndex d J × I) (JetIndex d J × I) F,
      ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card (JetIndex d J × I) : ℝ) * (2 * (c:ℝ)) ∧
      jointEnvelope (fun z => ∃ i j k, (raw i * U) j k = z) height ∧
      (∀ v i j k, ‖algebraMap F (receiveField F q place v) ((raw i * U) j k)‖ ≤
        max ((2 : ℝ)^B) ((2 : ℝ)^recvHeight * (T.factorial : ℝ)^c)) ∧
      (∀ (τ : F →+* ℂ) i j k, ‖τ ((raw i * U) j k)‖ ≤
        (2:ℝ)^aMax + c * (((T:ℝ)+1)^c * ((2:ℝ)^aMax * ((T:ℝ)+1)^c + 1))) := by
  intro raw T height
  refine commonPhysical q place recvHeight fw sample hs p B c hp R hr hp' bad bad' hf ha H hh hb
    raw ?_ b aa ?_ ?_ ?_ A Hbudget hA hcst hb₀ haa hbudget hrate aMax hmax
  · intro i
    apply jointWithZero (hrow i)
    rintro z ⟨u,k,r,rfl⟩
    unfold raw
    rcases jetCases (a u) i k r with h | ⟨n,hn,h⟩
    · left; rw [h]
    exact Or.inr ⟨u,n,hn,h.symm⟩
  · rintro u ⟨k,i⟩ ⟨r,j⟩ hij
    change i ≠ j at hij
    simp [raw, productJet_blockDiagonal, Matrix.blockDiagonal_apply, hij]
  · intro l u i hi k r
    unfold raw
    rcases jetCases (a u) i k r with h | ⟨n,hn,h⟩
    · rw [h]; simp <;> positivity
    rw [h]
    exact reg l u i hi n hn
  · intro l u i hi k r
    unfold raw
    rcases jetCases (a u) i k r with h | ⟨n,hn,h⟩
    · rw [h]; simp <;> positivity
    rw [h]
    exact reg' l u i hi n hn

#print axioms commonPhysicalJet

theorem commonPolynomialJet {V F I S : Type} [Fintype S] [Field F] [NumberField F]
    [AddCommGroup I] {d J : ℕ} [Fintype I] [DecidableEq I] [Nonempty I]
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
    (a : S → I → (Fin d → ℕ) → (MvPolynomial V F))
    (hrow : ∀ i, jointEnvelope (K := F) (fun z => ∃ u k, (∑ j, k j) ≤ J ∧ ∃ m, (a u i k).coeff m = z) H)
    (b : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (reg : ∀ (l : FinitePlace F) u i, i ∉ bad l → ∀ k, (∑ j, k j) ≤ J → ∀ m,
      l ((a u i k).coeff m) ≤ (2 : ℝ) ^ b l)
    (reg' : ∀ (l : InfinitePlace F) u i, i ∉ bad' l → ∀ k, (∑ j, k j) ≤ J → ∀ m,
      ‖l.embedding ((a u i k).coeff m)‖ ≤ (2 : ℝ) ^ aa l)
    (A Hbudget : ℝ) (hA : 0 ≤ A)
    (hcst : 1 + c * (((sample.card : ℝ)+1)^c * (((sample.card : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ A)
    (hb₀ : ∀ w, 0 ≤ b w) (haa : ∀ w, 0 ≤ aa w)
    (hbudget : ∀ q, coefficientCost q b aa ≤ Hbudget)
    (hrate : ∀ v : ↥(primesOverFinset place (𝓞 F)), b (FinitePlace.mk (vPrime (NeZero.ne place) v)) ≤
        receivingCost q recvHeight (FinitePlace.mk (vPrime (NeZero.ne place) v)))
    (aMax : ℝ) (hmax : ∀ v, aa v ≤ aMax) :
    let raw := fun u => productJet J (a u)
    let T := sample.card
    let height := (B + Hbudget + Real.log ((T.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2
    ∃ U : Matrix (JetIndex d J × I) (JetIndex d J × I) F,
      ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card (JetIndex d J × I) : ℝ) * (2 * (c:ℝ)) ∧
      jointEnvelope (fun z => ∃ i j k m, ((raw i * U.map (MvPolynomial.C : F →+* MvPolynomial V F)) j k).coeff m = z) height ∧
      (∀ v i j k m, ‖algebraMap F (receiveField F q place v) (((raw i * U.map (MvPolynomial.C : F →+* MvPolynomial V F)) j k).coeff m)‖ ≤
        max ((2 : ℝ)^B) ((2 : ℝ)^recvHeight * (T.factorial : ℝ)^c)) ∧
      (∀ (τ : F →+* ℂ) i j k m, ‖τ (((raw i * U.map (MvPolynomial.C : F →+* MvPolynomial V F)) j k).coeff m)‖ ≤
        (2:ℝ)^aMax + c * (((T:ℝ)+1)^c * ((2:ℝ)^aMax * ((T:ℝ)+1)^c + 1))) := by
  intro raw T height
  refine commonPolynomial q place recvHeight fw sample hs p B c hp R hr hp' bad bad' hf ha H hh hb
    raw ?_ b aa ?_ ?_ ?_ A Hbudget hA hcst hb₀ haa hbudget hrate aMax hmax
  · intro i
    apply jointWithZero (hrow i)
    rintro z ⟨u,k,r,m,rfl⟩
    unfold raw
    rcases jetCases (a u) i k r with h | ⟨n,hn,h⟩
    · left; rw [h]; simp
    exact Or.inr ⟨u,n,hn,m,by rw [h]⟩
  · rintro u ⟨k,i⟩ ⟨r,j⟩ hij
    change i ≠ j at hij
    simp [raw, productJet_blockDiagonal, Matrix.blockDiagonal_apply, hij]
  · intro l u i hi k r m
    unfold raw
    rcases jetCases (a u) i k r with h | ⟨n,hn,h⟩
    · rw [h]; simp <;> positivity
    rw [h]
    exact reg l u i hi n hn m
  · intro l u i hi k r m
    unfold raw
    rcases jetCases (a u) i k r with h | ⟨n,hn,h⟩
    · rw [h]; simp <;> positivity
    rw [h]
    exact reg' l u i hi n hn m

#print axioms commonPolynomialJet

end Q484.Mixed

