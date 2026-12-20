import Q484.HeightFull.ChosenOddApproxGroups
import Q484.MixedFull.PhysicalJetCorrections
namespace Q484.Local
open NumberField IsDedekindDomain Q484.Division Module

open Q484.Division
variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K))
    [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (v : ↥(primesOverFinset place (𝓞 F)))

theorem oddCorrectedReceive (ℓ : ℕ) (hunit : ¬ p ∣ ℓ) (z : F) (B T c : ℕ) (b : FinitePlace F → ℝ) (H : ℝ)
    (hb : b (FinitePlace.mk (vPrime (NeZero.ne place) v)) ≤
      receivingCost p H (FinitePlace.mk (vPrime (NeZero.ne place) v)))
    (hf : ∀ l : FinitePlace F, l z ≤
      max (l ((ℓ : F)^B))⁻¹ ((2 : ℝ)^b l * (l ((T.factorial : F)^c))⁻¹)) :
    ‖algebraMap F (receiveField F p place v) z‖ ≤
      max (1:ℝ) ((2 : ℝ)^H * (T.factorial : ℝ)^c) := by
  let l := FinitePlace.mk (vPrime (NeZero.ne place) v)
  have aux (n : ℕ) (hn : 0 < n) (R : ℝ) (hR : 0 ≤ R)
      (hz : ‖algebraMap F (receiveField F p place v) (z * (n : F))‖ ≤ R) :
      ‖algebraMap F (receiveField F p place v) z‖ ≤ R * n := by
    rw [map_mul, map_natCast, norm_mul] at hz
    have hpos : 0 < ‖(n : receiveField F p place v)‖ :=
      norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hn.ne')
    exact ((le_div_iff₀ hpos).mpr hz).trans (by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (padic_integer_inverse_le p hn) hR)
  rcases le_max_iff.mp (hf l) with h | h
  · apply le_max_of_le_left
    have hne : (ℓ:F) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hunit (h.symm ▸ dvd_zero p))
    have he : ‖algebraMap F (receiveField F p place v) (z * (ℓ:F)^B)‖ ≤ (2:ℝ)^(0:ℝ) := by
      apply receiveWeighted p place v _ 0
      simp only [receivingCost,mul_zero,Real.rpow_zero]
      change l _ ≤ 1
      rw [map_mul]
      exact (le_div_iff₀ (l.val.pos (pow_ne_zero B hne))).mp (by rw [one_div]; exact h)
    have hwo : v.val.LiesOver (Ideal.span {(p:ℤ)}) :=
      placeAbove_liesOver_int (NeZero.ne place) v (by infer_instance)
    have hu : (ℓ : 𝓞 F) ∉ v.val := by
      intro hh
      have hd := (Ideal.mem_of_liesOver v.val (Ideal.span {(p:ℤ)}) (ℓ:ℤ)).mpr (by simpa using hh)
      rw [Ideal.mem_span_singleton] at hd
      exact hunit (by exact_mod_cast hd)
    have unit := receive_unit F p place v ℓ hu
    rw [map_natCast] at unit
    rwa [map_mul,norm_mul,map_pow,norm_pow,unit,one_pow,mul_one,Real.rpow_zero] at he
  · apply le_max_of_le_right
    rw [← Nat.cast_pow]
    apply aux _ (pow_pos (Nat.factorial_pos _) _) _ (by positivity)
    apply receiveWeighted p place v _ H
    rw [Nat.cast_pow, map_mul]
    have hl := l.val.pos (show (T.factorial : F)^c ≠ 0 from
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_pos T).ne'))
    exact ((le_div_iff₀ hl).mp (by rw [div_eq_mul_inv]; exact h)).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hb)

end Q484.Local

namespace Q484.Mixed
open Q484.MovingCompare Q484.Division
open Q484.Local Q484.Smooth NumberField IsDedekindDomain
open scoped NumberField Classical

set_option maxHeartbeats 4200000 in
theorem oddPhysical {F I D S : Type} [Fintype S] [Field F] [NumberField F]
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
    (raw : S → Matrix (D × I) (D × I) F)
    (hrow : ∀ i, jointEnvelope (K := F) (fun z => ∃ u k r, raw u (k,i) (r,i) = z) H)
    (b : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (block : ∀ u (i j : D × I), i.2 ≠ j.2 → raw u i j = 0)
    (reg : ∀ (l : FinitePlace F) u i, i ∉ bad l → ∀ k r,
      l (raw u (k,i) (r,i)) ≤ (2 : ℝ) ^ b l)
    (reg' : ∀ (l : InfinitePlace F) u i, i ∉ bad' l → ∀ k r,
      ‖l.embedding (raw u (k,i) (r,i))‖ ≤ (2 : ℝ) ^ aa l)
    (A Hbudget : ℝ) (hA : 0 ≤ A)
    (hcst : 1 + c * (((sample.card : ℝ)+1)^c * (((sample.card : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ A)
    (hb₀ : ∀ w, 0 ≤ b w) (haa : ∀ w, 0 ≤ aa w)
    (hbudget : ∀ q, coefficientCost q b aa ≤ Hbudget)
    (hrate : ∀ v : ↥(primesOverFinset place (𝓞 F)), b (FinitePlace.mk (vPrime (NeZero.ne place) v)) ≤
        receivingCost q recvHeight (FinitePlace.mk (vPrime (NeZero.ne place) v)))
    (aMax : ℝ) (hmax : ∀ v, aa v ≤ aMax) :
    let T := sample.card
    let height := (2*(B:ℝ) + Hbudget + Real.log ((T.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2
    ∃ U : Matrix (D × I) (D × I) F,
      ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card (D × I) : ℝ) * (2 * (c:ℝ)) ∧
      (∀ v i j, ‖algebraMap F (receiveField F q place v) (U i j)‖ ≤ (T.factorial:ℝ)^c) ∧
      jointEnvelope (fun z => ∃ i j k, (raw i * U) j k = z) height ∧
      (∀ v i j k, ‖algebraMap F (receiveField F q place v) ((raw i * U) j k)‖ ≤
        max (1:ℝ) ((2 : ℝ)^recvHeight * (T.factorial : ℝ)^c)) ∧
      (∀ (τ : F →+* ℂ) i j k, ‖τ ((raw i * U) j k)‖ ≤
        (2:ℝ)^aMax + c * (((T:ℝ)+1)^c * ((2:ℝ)^aMax * ((T:ℝ)+1)^c + 1))) := by
  intro T height
  let e := Equiv.prodComm I D
  let Z := fun u => (raw u).submatrix e e
  obtain ⟨ℓ,hℓ,_,hunit,_,hcost⟩ := chosenBase q B
  obtain ⟨U,hU,hT,env,hfinite,hinfinite,_⟩ := odd_synchronous_letters_bounds q place ℓ hℓ hunit fw sample hs p B c hp R hr hp'
    bad bad' hf ha H hh hb Z hrow b aa (fun u i j h => block u (e i) (e j) h)
    reg reg' A Hbudget hA hcst hb₀ haa hbudget aMax hmax
  let V := U.submatrix e.symm e.symm
  have hrank : (1 - V).rank = (1 - U).rank := by
    have h : 1 - V = (1 - U).submatrix e.symm e.symm := by
      ext i j
      simp only [V, Matrix.sub_apply, Matrix.submatrix_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq]
    rw [h, Matrix.rank_submatrix]
  have he (u : S) (i j : D × I) : (raw u * V) i j = (Z u * U) (e.symm i) (e.symm j) := by
    rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp e]
    simp only [V, Z, Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  refine ⟨V,?_,fun v i j => hT v (e.symm i) (e.symm j),env.mono ?_ ?_,?_,?_⟩
  · rw [hrank, ← Fintype.card_congr e]
    exact hU
  · rintro z ⟨u,i,j,rfl⟩
    exact ⟨u,e.symm i,e.symm j,(he u i j).symm⟩
  · unfold height
    apply mul_le_mul_of_nonneg_right _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
    have hh' := (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr hcost
    linarith only [hh']
  · intro v u i j
    rw [he]
    exact oddCorrectedReceive q place v ℓ hunit _ B T c b recvHeight (hrate v)
      (fun w => hfinite w u (e.symm i) (e.symm j))
  · intro τ u i j
    rw [he]
    have hh' := hinfinite (InfinitePlace.mk τ) u (e.symm i) (e.symm j)
    rw [InfinitePlace.norm_embedding_eq] at hh'
    have ha' := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (hmax (InfinitePlace.mk τ))
    refine hh'.trans ?_
    gcongr

#print axioms oddPhysical
end Q484.Mixed


namespace Q484.Mixed
open Q484.MovingCompare Q484.Division
open Q484.Local Q484.Smooth NumberField IsDedekindDomain
open scoped NumberField Classical

set_option maxHeartbeats 4200000 in
theorem oddPolynomial {V F I D S : Type} [Fintype S] [Field F] [NumberField F]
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
    let height := (2*(B:ℝ) + Hbudget + Real.log ((T.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2
    ∃ U : Matrix (D × I) (D × I) F,
      ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card (D × I) : ℝ) * (2 * (c:ℝ)) ∧
      (∀ v i j, ‖algebraMap F (receiveField F q place v) (U i j)‖ ≤ (T.factorial:ℝ)^c) ∧
      jointEnvelope (fun z => ∃ i j k m, ((raw i * U.map (MvPolynomial.C : F →+* MvPolynomial V F)) j k).coeff m = z) height ∧
      (∀ v i j k m, ‖algebraMap F (receiveField F q place v) (((raw i * U.map (MvPolynomial.C : F →+* MvPolynomial V F)) j k).coeff m)‖ ≤
        max (1:ℝ) ((2 : ℝ)^recvHeight * (T.factorial : ℝ)^c)) ∧
      (∀ (τ : F →+* ℂ) i j k m, ‖τ (((raw i * U.map (MvPolynomial.C : F →+* MvPolynomial V F)) j k).coeff m)‖ ≤
        (2:ℝ)^aMax + c * (((T:ℝ)+1)^c * ((2:ℝ)^aMax * ((T:ℝ)+1)^c + 1))) := by
  intro T height
  let Z := fun w : S × ↥(jetSupport raw) => (raw w.1).map (fun q => q.coeff w.2.val)
  have row (i : I) : jointEnvelope (K := F) (fun z => ∃ w k r, Z w (k,i) (r,i) = z) H :=
    jetScalar_row raw i (hrow i)
  obtain ⟨U,rank,hT,env,fin,arch⟩ := oddPhysical q place recvHeight fw sample hs p B c hp R hr hp'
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
  refine ⟨U,rank,hT,?_,?_,?_⟩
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

#print axioms oddPolynomial
end Q484.Mixed


namespace Q484.Mixed
open Q484.MovingCompare Q484.Division
open Q484.Local Q484.Smooth NumberField IsDedekindDomain
open scoped NumberField Classical
set_option maxHeartbeats 4400000

private theorem oddJetCases {I R : Type} [DecidableEq I] [Zero R] {d J : ℕ}
    (a : I → (Fin d → ℕ) → R) (y : I) (k r : JetIndex d J) :
    productJet J a (k,y) (r,y) = 0 ∨
    ∃ n, (∑ i, n i) ≤ J ∧ productJet J a (k,y) (r,y) = a y n := by
  rw [productJet_blockDiagonal, Matrix.blockDiagonal_apply]
  simp only [if_true, Matrix.of_apply]
  split
  · exact Or.inr ⟨k.val-r.val,(Finset.sum_le_sum (fun i _ => Nat.sub_le (k.val i) (r.val i))).trans k.property.le,rfl⟩
  exact Or.inl rfl

theorem oddPolynomialJet {V F I S : Type} [Fintype S] [Field F] [NumberField F]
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
    let height := (2*(B:ℝ) + Hbudget + Real.log ((T.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2
    ∃ U : Matrix (JetIndex d J × I) (JetIndex d J × I) F,
      ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card (JetIndex d J × I) : ℝ) * (2 * (c:ℝ)) ∧
      (∀ v i j, ‖algebraMap F (receiveField F q place v) (U i j)‖ ≤ (T.factorial:ℝ)^c) ∧
      jointEnvelope (fun z => ∃ i j k m, ((raw i * U.map (MvPolynomial.C : F →+* MvPolynomial V F)) j k).coeff m = z) height ∧
      (∀ v i j k m, ‖algebraMap F (receiveField F q place v) (((raw i * U.map (MvPolynomial.C : F →+* MvPolynomial V F)) j k).coeff m)‖ ≤
        max (1:ℝ) ((2 : ℝ)^recvHeight * (T.factorial : ℝ)^c)) ∧
      (∀ (τ : F →+* ℂ) i j k m, ‖τ (((raw i * U.map (MvPolynomial.C : F →+* MvPolynomial V F)) j k).coeff m)‖ ≤
        (2:ℝ)^aMax + c * (((T:ℝ)+1)^c * ((2:ℝ)^aMax * ((T:ℝ)+1)^c + 1))) := by
  intro raw T height
  refine oddPolynomial q place recvHeight fw sample hs p B c hp R hr hp' bad bad' hf ha H hh hb
    raw ?_ b aa ?_ ?_ ?_ A Hbudget hA hcst hb₀ haa hbudget hrate aMax hmax
  · intro i
    apply jointWithZero (hrow i)
    rintro z ⟨u,k,r,m,rfl⟩
    unfold raw
    rcases oddJetCases (a u) i k r with h | ⟨n,hn,h⟩
    · left; rw [h]; simp
    exact Or.inr ⟨u,n,hn,m,by rw [h]⟩
  · rintro u ⟨k,i⟩ ⟨r,j⟩ hij
    change i ≠ j at hij
    simp [raw, productJet_blockDiagonal, Matrix.blockDiagonal_apply, hij]
  · intro l u i hi k r m
    unfold raw
    rcases oddJetCases (a u) i k r with h | ⟨n,hn,h⟩
    · rw [h]; simp <;> positivity
    rw [h]
    exact reg l u i hi n hn m
  · intro l u i hi k r m
    unfold raw
    rcases oddJetCases (a u) i k r with h | ⟨n,hn,h⟩
    · rw [h]; simp <;> positivity
    rw [h]
    exact reg' l u i hi n hn m

#print axioms oddPolynomialJet

end Q484.Mixed

