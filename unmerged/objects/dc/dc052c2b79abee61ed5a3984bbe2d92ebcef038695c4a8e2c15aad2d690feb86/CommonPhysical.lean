import Q484.AddChange.LetterSum
import Q484.Local.SampledLettersRate
import Q484.MovingCompare.CorrectionBudget
import Q484.Local.SynchronousGroups
namespace Q484.Mixed
open Q484.MovingCompare Q484.Division
open Q484.Local Q484.Smooth NumberField IsDedekindDomain
open scoped NumberField Classical

set_option maxHeartbeats 4200000 in
theorem commonPhysical {F I D S : Type} [Fintype S] [Field F] [NumberField F]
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
    let height := (B + Hbudget + Real.log ((T.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2
    ∃ U : Matrix (D × I) (D × I) F,
      ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card (D × I) : ℝ) * (2 * (c:ℝ)) ∧
      jointEnvelope (fun z => ∃ i j k, (raw i * U) j k = z) height ∧
      (∀ v i j k, ‖algebraMap F (receiveField F q place v) ((raw i * U) j k)‖ ≤
        max ((2 : ℝ)^B) ((2 : ℝ)^recvHeight * (T.factorial : ℝ)^c)) ∧
      (∀ (τ : F →+* ℂ) i j k, ‖τ ((raw i * U) j k)‖ ≤
        (2:ℝ)^aMax + c * (((T:ℝ)+1)^c * ((2:ℝ)^aMax * ((T:ℝ)+1)^c + 1))) := by
  intro T height
  let e := Equiv.prodComm I D
  let Z := fun u => (raw u).submatrix e e
  obtain ⟨U,hU,env,hfinite,hinfinite,_⟩ := synchronous_letters_bounds fw sample hs p B c hp R hr hp'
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
  refine ⟨V,?_,env.mono ?_ le_rfl,?_,?_⟩
  · rw [hrank, ← Fintype.card_congr e]
    exact hU
  · rintro z ⟨u,i,j,rfl⟩
    exact ⟨u,e.symm i,e.symm j,(he u i j).symm⟩
  · intro v u i j
    rw [he]
    exact correctedReceive q place v _ B T c b recvHeight (hrate v)
      (fun w => hfinite w u (e.symm i) (e.symm j))
  · intro τ u i j
    rw [he]
    have hh' := hinfinite (InfinitePlace.mk τ) u (e.symm i) (e.symm j)
    rw [InfinitePlace.norm_embedding_eq] at hh'
    have ha' := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (hmax (InfinitePlace.mk τ))
    refine hh'.trans ?_
    gcongr

#print axioms commonPhysical
end Q484.Mixed

