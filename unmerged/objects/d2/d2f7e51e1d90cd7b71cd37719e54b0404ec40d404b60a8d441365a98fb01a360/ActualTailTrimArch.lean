import Q484.SignedFull.ActualTrimIntegral
import Q484.MixedFull.LiftSample
import Q484.SignedFull.RightLiftSite
import Q484.SignedFull.LiftBoundIntegral
import Q484.MixedFull.RightNodes

namespace Q484.HeightGrid
open Q484.Crystal Q484.Criterion Q484.Readout Q484.Tensor MvPolynomial
open Q484.Smooth Q484.Spectral Q484.MovingCompare Q484.Local Q484.Mixed IsDedekindDomain
open scoped Classical NumberField
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {I J V X F Ξ W : Type} [Field F] [NumberField F] [Fintype X] [DecidableEq X]
    [Nonempty X] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (row col : J → I) (scale : ℕ) (idx : V → Option (MarkIndex I J))

theorem actual_tail_lift_arch (p : ℕ) [Fact p.Prime] (K : W → Type)
    [∀ v, NormedField (K v)] [∀ v, IsUltrametricDist (K v)]
    [∀ v, NormedAlgebra ℚ_[p] (K v)]
    (σ : ∀ v, F →+* K v) (x : ∀ v, MarkParam I J → K v)
    (prime : W → HeightOneSpectrum (𝓞 F))
    (compat : ∀ v a, ‖σ v a‖ ≤ 1 → (prime v).valuation F a ≤ 1)
    (dense : ∀ v, DenseRange (σ v)) (fw : complexBallApproximation F)
    (op : W → Ξ → Matrix X X (MvPolynomial V F))
    (A : Ξ → Matrix X X F) (R : Matrix X X F) (corr : W → Matrix X X F)
    (Dstar : ∀ v, Ξ → Matrix X X (K v)) (deleted : ℕ)
    (H P : ℝ) (hH : 0 ≤ H) (hP : 0 ≤ P)
    (hu : ∀ v z, ((A z).map (σ v) - Dstar v z).rank ≤ deleted)
    (hL : ∀ v z i j, ‖σ v ((A z * R) i j)‖ ≤ (2:ℝ)^H) :
    let D := fun v z => (op v z).map (fun f => eval (x v)
      (MvPolynomial.map (σ v) (chartSubstitution row col scale idx f)))
    let E := fun v z => (A z * R).map (σ v) - Dstar v z + D v z * (1 - (corr v).map (σ v))
    let e := ⌈H / (Real.log p / Real.log 2)⌉₊
    let m := 2 * e + ⌈40 * P / (Real.log p / Real.log 2)⌉₊ + 1
    (∀ v z i j, ‖Dstar v z i j - D v z i j‖ ≤ (2:ℝ)^(-40*P)) →
    (∀ v z i j, ‖(D v z * (corr v).map (σ v)) i j‖ ≤ (2:ℝ)^H) →
    ∃ lift : W → Ξ → Matrix X X F,
      (∀ v z i j, ∃ t : 𝓞 F, ((p^(2*e):ℕ):F) * lift v z i j = algebraMap (𝓞 F) F t) ∧
      (∀ v z i j (τ : F →+* ℂ), ‖τ (lift v z i j)‖ ≤ (Fintype.card X : ℝ) *
          (Real.exp (ballThreshold F) * (p:ℝ)^m / (p:ℝ)^e)^2) ∧
      jointEnvelope (K := F) (fun t => ∃ v z i j, lift v z i j = t)
        (2 * (e:ℝ) * Real.log p + Real.log (max 1 ((Fintype.card X : ℝ) *
          (Real.exp (ballThreshold F) * (p:ℝ)^m / (p:ℝ)^e)^2))) ∧
      (∀ v z, (lift v z).rank ≤ (E v z).rank ∧
        (E v z).rank ≤ deleted + (1 - R).rank + (1 - corr v).rank) ∧
      (∀ v z i j, ‖E v z i j - σ v (lift v z i j)‖ ≤ (2:ℝ)^(-40*P)) ∧
      ∀ v z i j,
        let raw := op v z * (corr v).map (C : F →+* MvPolynomial V F) + (lift v z).map C
        localPair ((2:ℝ)^H) ((2:ℝ)^(-40*P)) (σ v ((A z * R) i j))
          (eval (x v) (MvPolynomial.map (σ v) (chartSubstitution row col scale idx (raw i j)))) := by
  intro D E e m ht hc
  have hs : (2:ℝ)^(-40*P) ≤ (2:ℝ)^H :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hE (s : W × Ξ) : ∀ i j, ‖E s.1 s.2 i j‖ ≤ (2:ℝ)^H :=
    correction_size (fun _ _ => IsUltrametricDist.norm_add_le_max _ _)
      ((A s.2 * R).map (σ s.1)) (Dstar s.1 s.2) (D s.1 s.2) ((corr s.1).map (σ s.1))
      _ (hL s.1 s.2) (hc s.1 s.2) (fun i j => (ht s.1 s.2 i j).trans hs)
  let _ : ∀ v, Algebra F (K v) := fun v => (σ v).toAlgebra
  obtain ⟨L,hden,hr,hl,harch,hj⟩ := liftBoundIntegral (F := F) p (fun s : W × Ξ => K s.1)
    (fun s => prime s.1) (fun s => compat s.1) (fun s => dense s.1)
    fw H P hH (fun s => E s.1 s.2) hE
  refine ⟨fun v z => L (v,z), fun v z => hden (v,z), fun v z => harch (v,z), ?_, ?_, fun v z => hl (v,z), ?_⟩
  · refine hj.mono ?_ le_rfl
    rintro t ⟨v,z,i,j,rfl⟩
    exact ⟨(v,z),i,j,rfl⟩
  · intro v z
    exact ⟨(Q484.General.rank_map_lower (σ v) (L (v,z))).trans (hr (v,z)),
      whole_both_rank (σ v) (Equiv.refl X) (A z) R (corr v) (Dstar v z) (D v z) deleted (hu v z)⟩
  · intro v
    have pair := right_lift_site row col scale idx (σ v)
      (fun _ _ => IsUltrametricDist.norm_add_le_max _ _) (x v) (op v)
      (fun z => A z * R) (Dstar v) (corr v) (fun z => L (v,z))
      hs hs (hL v) (ht v) (fun z => hl (v,z))
    simpa only [max_self] using pair

#print axioms actual_tail_lift_arch
end Q484.HeightGrid


namespace Q484.HeightGrid
open Q484.Tensor Q484.Spectral Q484.MovingCompare Q484.Division Q484.Mixed Q484.Crystal Q484.Criterion Q484.Readout
open Q484.Local Q484.Smooth NumberField IsDedekindDomain MvPolynomial
open scoped NumberField Classical
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
theorem actual_tail_trim_arch {F I S : Type} [Fintype S] [Field F] [NumberField F]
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
    (aMax : ℝ) (hmax : ∀ v, aa v ≤ aMax)
    {I₀ J₀ V : Type} [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀]
    [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)]
    [Nonempty (JetIndex d J)]
    (row col : J₀ → I₀) (scale : ℕ) (idx : V → Option (MarkIndex I₀ J₀))
    (poly : S → I → (Fin d → ℕ) → MvPolynomial V F)
    (hpoly : ∀ i, jointEnvelope (K := F) (fun z => ∃ u k, (∑ j, k j) ≤ J ∧ ∃ m, (poly u i k).coeff m = z) H)
    (regPoly : ∀ (l : FinitePlace F) u i, i ∉ bad l → ∀ k, (∑ j, k j) ≤ J → ∀ m,
      l ((poly u i k).coeff m) ≤ (2 : ℝ) ^ b l)
    (regPoly' : ∀ (l : InfinitePlace F) u i, i ∉ bad' l → ∀ k, (∑ j, k j) ≤ J → ∀ m,
      ‖l.embedding ((poly u i k).coeff m)‖ ≤ (2 : ℝ) ^ aa l)
    (P M : ℝ) (hP : 0 ≤ P) (hM : 0 ≤ M)
    (hsize : max ((2 : ℝ)^B) ((2 : ℝ)^recvHeight * (sample.card.factorial : ℝ)^c) ≤ (2:ℝ)^M) :
    let W := ↥(primesOverFinset place (𝓞 F))
    let Y := JetIndex d J × I
    let K := receiveField F q place
    let σ := fun v : W => algebraMap F (K v)
    let raw := fun u => productJet J (a u)
    ∀ (x : ∀ v : W, MarkParam I₀ J₀ → K v) (shift : W → Equiv.Perm I)
      (except : W → S → Finset I),
    let op := fun v u => waveShear (productPerm d J (shift v)) (productJet J (poly u))
    let D := fun v u => (op v u).map (fun f => eval (x v)
      (MvPolynomial.map (σ v) (chartSubstitution row col scale idx f)))
    let e := ⌈M / (Real.log q / Real.log 2)⌉₊
    let m := 2 * e + ⌈40 * P / (Real.log q / Real.log 2)⌉₊ + 1
    ∀ (deleted : ℕ), (∀ v u, Fintype.card (JetIndex d J) * (except v u).card ≤ deleted) →
    (∀ v u y, y ∉ except v u → ∀ j, (∑ t, j t) ≤ J →
      ‖σ v (a u y j) - eval (chartArgument row col scale (x v) ∘ idx)
        (MvPolynomial.map (σ v) (poly u (shift v y) j))‖ ≤ (2:ℝ)^(-40*P)) →
    (∀ v i, ‖chartArgument row col scale (x v) (idx i)‖ ≤ 1) →
    ∃ T : Matrix Y Y F,
    let corr := fun v => waveShear (productPerm d J (shift v)) T
    ((1 - T).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * (c:ℝ)) ∧
    jointEnvelope (fun z => ∃ u i j m, ((productJet J (poly u) * T.map (C : F →+* MvPolynomial V F)) i j).coeff m = z)
      ((B + Hbudget + Real.log ((sample.card.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2) ∧
    ∃ U : Matrix Y Y F, ∃ Z : ∀ v, S → Matrix Y Y (K v),
      (∀ v u, ((raw u).map (σ v) - Z v u).rank ≤ deleted) ∧
      (∀ v u i j, ‖σ v ((raw u * U) i j)‖ ≤ (2:ℝ)^M) ∧
      (∀ v u i j, ‖Z v u i j - D v u i j‖ ≤ (2:ℝ)^(-40*P)) ∧
      (∀ v u i j, ‖(D v u * (corr v).map (σ v)) i j‖ ≤ (2:ℝ)^M) ∧
      ∃ lift : W → S → Matrix Y Y F,
      (∀ (τ : F →+* ℂ) u i j, ‖τ ((raw u * U) i j)‖ ≤
        (2:ℝ)^aMax + c * (((sample.card:ℝ)+1)^c * ((2:ℝ)^aMax * ((sample.card:ℝ)+1)^c + 1))) ∧
      (∀ (τ : F →+* ℂ) u i j m₀,
        ‖τ (((productJet J (poly u) * T.map (C : F →+* MvPolynomial V F)) i j).coeff m₀)‖ ≤
        (2:ℝ)^aMax + c * (((sample.card:ℝ)+1)^c * ((2:ℝ)^aMax * ((sample.card:ℝ)+1)^c + 1))) ∧
      (∀ v u i j (τ : F →+* ℂ), ‖τ (lift v u i j)‖ ≤ (Fintype.card Y : ℝ) *
          (Real.exp (ballThreshold F) * (q:ℝ)^m / (q:ℝ)^e)^2) ∧
      (∀ v (τ : F →+* ℂ) u i j m₀,
        ‖τ (((op v u * (corr v).map (C : F →+* MvPolynomial V F) +
          (lift v u).map C : Matrix Y Y (MvPolynomial V F)) i j).coeff m₀)‖ ≤
        (2:ℝ)^aMax + c * (((sample.card:ℝ)+1)^c * ((2:ℝ)^aMax * ((sample.card:ℝ)+1)^c + 1)) +
        (Fintype.card Y : ℝ) * (Real.exp (ballThreshold F) * (q:ℝ)^m / (q:ℝ)^e)^2) ∧
      (∀ v u i j, ∃ t : 𝓞 F, ((q^(2*e):ℕ):F) * lift v u i j = algebraMap (𝓞 F) F t) ∧
      jointEnvelope (K := F) (fun z => ∃ v u i j d,
        ((op v u * (corr v).map (C : F →+* MvPolynomial V F) +
          (lift v u).map C : Matrix Y Y (MvPolynomial V F)) i j).coeff d = z)
        (((B + Hbudget + Real.log ((sample.card.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2) +
         (2 * (e:ℝ) * Real.log q + Real.log (max 1 ((Fintype.card Y : ℝ) *
          (Real.exp (ballThreshold F) * (q:ℝ)^m / (q:ℝ)^e)^2))) + Real.log 2) ∧
      ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * (c:ℝ)) ∧
      jointEnvelope (fun z => ∃ i j k, (raw i * U) j k = z)
        ((B + Hbudget + Real.log ((sample.card.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2) ∧
      jointEnvelope (K := F) (fun t => ∃ v u i j, lift v u i j = t)
        (2 * (e:ℝ) * Real.log q + Real.log (max 1 ((Fintype.card Y : ℝ) *
          (Real.exp (ballThreshold F) * (q:ℝ)^m / (q:ℝ)^e)^2))) ∧
      (∀ v u, (lift v u).rank ≤ deleted + (1 - U).rank + (1 - corr v).rank) ∧
      ∀ v u i j,
        let repl := op v u * (corr v).map (C : F →+* MvPolynomial V F) + (lift v u).map C
        localPair ((2:ℝ)^M) ((2:ℝ)^(-40*P)) (σ v ((raw u * U) i j))
          (eval (x v) (MvPolynomial.map (σ v) (chartSubstitution row col scale idx (repl i j)))) := by
  intro W Y K σ raw x shift except op D e m deleted hbad ht hx
  obtain ⟨T,hrT,envT,hT,hTA⟩ := commonPolynomialJet q place recvHeight fw sample hs p B c hp R
    hr hp' bad bad' hf ha H hh hb poly hpoly b aa regPoly regPoly' A Hbudget hA hcst hb₀ haa hbudget hrate aMax hmax
  let corr := fun v => waveShear (productPerm d J (shift v)) T
  have hc : ∀ v u i j, ‖(D v u * (corr v).map (σ v)) i j‖ ≤ (2:ℝ)^M := by
    intro v u i j
    simp only [D, Matrix.mul_apply, Matrix.map_apply, chartSubstitution_eval]
    exact (trimSample_unit (σ v) (chartArgument row col scale (x v) ∘ idx)
      (productPerm d J (shift v)) (productJet J (poly u)) T (by positivity) (hx v)
      (hT v u) i j).trans hsize
  obtain ⟨U,hr,henv,hL,hLA⟩ := commonPhysicalJet q place recvHeight fw sample hs p B c hp R
    hr hp' bad bad' hf ha H hh hb a hrow b aa reg reg' A Hbudget hA hcst hb₀ haa hbudget hrate aMax hmax
  have rows (v : W) (u : S) : ∃ Z : Matrix Y Y (K v),
      ((raw u).map (σ v) - Z).rank ≤ deleted ∧
      ∀ i j, ‖Z i j - D v u i j‖ ≤ (2:ℝ)^(-40*P) := by
    have hh' := productJet_close (J := J) (a u) (poly u) (shift v) (σ v)
      (chartArgument row col scale (x v) ∘ idx) (except v u) (by positivity) (ht v u)
    obtain ⟨Z,hZ,he⟩ := deleted_rows (σ v) (raw u) (D v u)
      ((Finset.univ (α := JetIndex d J)) ×ˢ except v u) (ε := (2:ℝ)^(-40*P)) (by positivity)
      (by
        intro i hi j
        simp only [D, Matrix.map_apply, chartSubstitution_eval]
        exact hh' i hi j)
    exact ⟨Z,hZ.trans (by simpa only [Finset.card_product,Finset.card_univ] using hbad v u),he⟩
  choose Z hu hz using rows
  obtain ⟨lift,hden,harch,hj,hl,_,pair⟩ := actual_tail_lift_arch row col scale idx q (receiveField F q place)
    σ x (vPrime (F := F) (NeZero.ne place)) (receive_compatible F q place)
    (receive_dense F q place) fw op raw U corr Z deleted M P hM hP hu
    (fun v u i j => (hL v u i j).trans hsize) hz hc
  refine ⟨T,hrT,envT,U,Z,hu,(fun v u i j => (hL v u i j).trans hsize),hz,hc,
    lift,hLA,hTA,harch,?_,hden,?_,hr,henv,hj,fun v u => (hl v u).1.trans (hl v u).2,pair⟩
  · intro v τ u i j m₀
    exact liftSample_arch (productPerm d J (shift v)) (productJet J (poly u)) T (lift v u)
      τ _ ((Fintype.card Y : ℝ) * (Real.exp (ballThreshold F) * (q:ℝ)^m / (q:ℝ)^e)^2)
      (by positivity) (hTA τ u) (fun i j => harch v u i j τ) i j m₀
  exact trim_replacement_envelope (fun v => productPerm d J (shift v))
    (fun u => productJet J (poly u)) T lift envT hj

#print axioms trim_replacement_envelope
#print axioms actual_tail_trim_arch
end Q484.HeightGrid

