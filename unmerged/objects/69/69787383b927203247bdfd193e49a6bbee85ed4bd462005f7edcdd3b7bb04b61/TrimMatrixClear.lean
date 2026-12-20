import Q484.MixedFull.PhysicalJetCorrections
import Q484.Local.EnvelopeIdeal
import Q484.AddChange.LetterSum
import Q484.Local.SampledLettersRate
import Q484.MovingCompare.CorrectionBudget
import Q484.Local.SynchronousGroups
namespace Q484.Mixed
open Q484.MovingCompare Q484.Division
open Q484.Local Q484.Smooth NumberField IsDedekindDomain
open scoped NumberField Classical

set_option maxHeartbeats 4200000 in
theorem commonPhysicalClear {F I D S : Type} [Fintype S] [Field F] [NumberField F]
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
      jointEnvelope (fun z => ∃ j k, U j k = z) height ∧
      jointEnvelope (fun z => ∃ i j k, (raw i * U) j k = z) height ∧
      (∀ v i j k, ‖algebraMap F (receiveField F q place v) ((raw i * U) j k)‖ ≤
        max ((2 : ℝ)^B) ((2 : ℝ)^recvHeight * (T.factorial : ℝ)^c)) ∧
      (∀ (τ : F →+* ℂ) i j k, ‖τ ((raw i * U) j k)‖ ≤
        (2:ℝ)^aMax + c * (((T:ℝ)+1)^c * ((2:ℝ)^aMax * ((T:ℝ)+1)^c + 1))) := by
  intro T height
  let X : Option S → Matrix (D × I) (D × I) F := fun o => o.elim 1 raw
  have row (i : I) : jointEnvelope (K := F) (fun z => ∃ u k r, X u (k,i) (r,i) = z) H := by
    obtain ⟨f,a,hf',ha',cf,ca,cost⟩ := hrow i
    refine ⟨f,a,hf',ha',?_,?_,cost⟩
    · rintro v z ⟨_|u,k,r,rfl⟩
      · have hv := hf' v
        by_cases h : k = r <;> simp only [X,Option.elim,Matrix.one_apply,Prod.mk.injEq,h,and_true,ite_true,ite_false,map_zero,map_one,norm_zero,norm_one] <;> first | positivity | exact hv | exact Real.one_le_exp hv | linarith
      exact cf v _ ⟨u,k,r,rfl⟩
    · rintro v z ⟨_|u,k,r,rfl⟩
      · have hv := ha' v
        by_cases h : k = r <;> simp only [X,Option.elim,Matrix.one_apply,Prod.mk.injEq,h,and_true,ite_true,ite_false,map_zero,map_one,norm_zero,norm_one] <;> first | positivity | exact hv | exact Real.one_le_exp hv | linarith
      exact ca v _ ⟨u,k,r,rfl⟩
  have bx : ∀ u (i j : D × I), i.2 ≠ j.2 → X u i j = 0 := by
    rintro (_|u) i j h
    · simp [X,Option.elim,Matrix.one_apply,show i ≠ j from fun he => h (congrArg Prod.snd he)]
    exact block u i j h
  have rf : ∀ (l : FinitePlace F) u i, i ∉ bad l → ∀ k r,
      l (X u (k,i) (r,i)) ≤ (2 : ℝ) ^ b l := by
    rintro v (_|u) i hi k r
    · have hv := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) (hb₀ v)
      by_cases h : k = r <;> simp only [X,Option.elim,Matrix.one_apply,Prod.mk.injEq,h,and_true,ite_true,ite_false,map_zero,map_one,norm_zero,norm_one] <;> first | positivity | exact hv | exact Real.one_le_exp hv | linarith
    exact reg v u i hi k r
  have ra : ∀ (l : InfinitePlace F) u i, i ∉ bad' l → ∀ k r,
      ‖l.embedding (X u (k,i) (r,i))‖ ≤ (2 : ℝ) ^ aa l := by
    rintro v (_|u) i hi k r
    · have hv := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) (haa v)
      by_cases h : k = r <;> simp only [X,Option.elim,Matrix.one_apply,Prod.mk.injEq,h,and_true,ite_true,ite_false,map_zero,map_one,norm_zero,norm_one] <;> first | positivity | exact hv | exact Real.one_le_exp hv | linarith
    exact reg' v u i hi k r
  obtain ⟨U,rank,env,fin,arch⟩ := commonPhysical q place recvHeight fw sample hs p B c hp R hr hp'
    bad bad' hf ha H hh hb X row b aa bx rf ra A Hbudget hA hcst hb₀ haa hbudget hrate aMax hmax
  refine ⟨U,rank,env.mono ?_ le_rfl,env.mono ?_ le_rfl,fun v u => fin v (some u),fun v u => arch v (some u)⟩
  · rintro z ⟨j,k,rfl⟩
    exact ⟨none,j,k,by simp [X,Option.elim]⟩
  · rintro z ⟨u,j,k,rfl⟩
    exact ⟨some u,j,k,rfl⟩
#print axioms commonPhysicalClear
end Q484.Mixed
