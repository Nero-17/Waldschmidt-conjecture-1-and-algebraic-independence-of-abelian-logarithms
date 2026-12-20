import Q484.SignedDirection.InjectActualJoint
import Q484.HeightFull.ChosenStage
namespace Q484.Height
open Q484.HeightGrid Q484.Main Q484.Crystal Q484.Readout Q484.Stopping Q484.Criterion
open Q484.Scales Q484.Signed Filter MvPolynomial
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

set_option maxHeartbeats 1600000 in
def directionStageRun82 (row col : J → I)
    (Ω : Matrix (Fin 2) (Fin 2) ℂ) (B : I → Fin 2 → ℂ) (γ : J → ℂ)
    (p : ℕ) [Fact p.Prime] (x : MarkParam I J → ℚ_[p])
     : Prop :=
      let U := Ω.adjugate
      ∀ f : MvPolynomial (MarkIndex I J) ℚ, f ≠ 0 → aeval (projectMarks x) f = 0 →
        ∀ a : MarkIndex I J → ℤ, aeval (fun i => (a i : ℂ)) f ≠ 0 →
        ∀ (r : ℕ), 0 < r → ∀ (c : (Fin (2*r) → Col I J) → ℚ),
          let Φ := continuousRationalFunctional ℂ c
          (∀ y, Φ (markedSample r U y) = U.det ^ r * aeval y f) →
          let d := Fintype.card (MarkWord I J (2*r))
          let w := twistStoppedVector row col 1 Ω B γ 0
          ∃ b₀ : ℕ, 0 < b₀ ∧
          ∃ j : ℕ → ℕ, Tendsto (fun l => stageSize d (level b₀ d l) (j l)) atTop atTop ∧
            (∀ᶠ l in atTop, ∀ i < j l,
              cutoff b₀ l i ≤ ((2^((stageSize d (level b₀ d l) (j l))^4) : ℕ) : ℤ) ∧
              stageError d (level b₀ d l) i ≤ ((2:ℝ)^(2*(stageSize d (level b₀ d l) (j l))^5))⁻¹) ∧
            let W := fun l => markedStage r w (cutoff b₀ l) (stageError d (level b₀ d l)) (j l)
            let scale := fun l => stageSize d (level b₀ d l) (j l)
            MarkStable row col 1 1 r w (cutoff b₀) j (level b₀ d) ∧
            ∃ (seq q : ℕ → ℕ) (forms : ℕ → Set ((Fin (2*r) → Col I J) → ℤ))
              (pool : ℕ → Finset ℕ) (u v : ℕ),
              (∀ᶠ l in atTop, seq l = sampledIndex (forms l) (pool l) (q l) ∧
                ConditionedAt (fun _ : Fin (2*r) => (Col.scalar : Col I J)) (pureCoordinates (2*r) w)
                  (forms l) (pool l) p (2*r) (scale l) (q l)) ∧
              ∀ᶠ l in atTop, ∃ t b : ℕ, t ≤ seq l ^ u ∧ b ≤ seq l ^ v ∧
                ReceivingBatch row col r f a p x U (W l) Φ (((2:ℝ)^((seq l)^4))⁻¹) t b
end Q484.Height
namespace Q484.Signed
open Q484.Main Q484.Readout Q484.Stopping Q484.Criterion Q484.Scales
open Module PowerSeries Filter Topology Q484.Height Q484.Mixed Q484.Crystal Q484.HeightGrid
open scoped Classical TensorProduct
local instance directionJointStagePrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 4096 in
theorem chosen_direction_joint_stage82 (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    [AddGroup.FG (W.map (Int.castRingHom ℚ)).Point] (hW : W.Δ ≠ 0)
    [∀ q, TopologicalSpace (bernardiFibre W q)] [∀ q, IsTopologicalAddGroup (bernardiFibre W q)]
    [∀ q, CompactSpace (bernardiFibre W q)] [∀ q, T2Space (bernardiFibre W q)]
    [∀ q, TotallyDisconnectedSpace (bernardiFibre W q)]
    (lift : ∀ q : Nat.Primes, ∃ x y z : bernardiFibre W q → ℚ_[q.val],
      ContinuousAt x 0 ∧ ContinuousAt y 0 ∧ ContinuousAt z 0 ∧
      x 0 = 0 ∧ y 0 ≠ 0 ∧ z 0 = 0 ∧
      ∀ᶠ A in 𝓝 0, A ≠ 0 → z A ≠ 0 ∧
        x A = bernardiActualX W q.val A * z A ∧ y A = bernardiActualY W q.val A * z A)
    (e : ℚ_[p.val] → bernardiFibre W p)
    (he : Filter.map e (𝓝 0) = 𝓝 0)
    (ha : ∀ᶠ z : ℚ_[p.val] × ℚ_[p.val] in 𝓝 0, e (z.1+z.2) = e z.1 + e z.2)
    (a : BernardiAnalytic ((bernardiCurve W).map (algebraMap ℚ ℚ_[p.val])))
    (ht : ∀ᶠ z in 𝓝 0, a.t z = bernardiProjectiveT W p.val
      (bernardiActualX W p.val (e z)) (bernardiActualY W p.val (e z)))
    (complexChart : BernardiAnalytic ((bernardiCurve W).map (algebraMap ℚ ℂ)))
    (g : PowerSeries ℂ) (cg : constantCoeff g = 1) (dg : constantCoeff (derivative g) = 0)
    (f df : ℂ → ℂ) (hf : ∀ z, SeriesValue z (X*g) (f z))
    (hd : ∀ z, SeriesValue z (derivative (X*g)) (df z))
    (curv : ∀ᶠ z in 𝓝 (0 : ℂ), ∃ u : ℂ,
      SeriesValue z (derivative (derivative (X*g))) u ∧
      complexChart.w z*(u*f z-(df z)^2) =
        -(complexChart.t z+(((W.b₂ : ℚ)/12 : ℚ) : ℂ)*complexChart.w z)*(f z)^2)
    (fw : ∀ z v q, BernardiEntireIdentity f df z v q)
    [Fintype (Col (Fin (finrank ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point))) (PairIndex (Fin (finrank ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point)))))] [DecidableEq (Col (Fin (finrank ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point))) (PairIndex (Fin (finrank ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point)))))]
    (base : Basis (Fin (finrank ℤ (W.map (Int.castRingHom ℚ)).Point)) ℤ ((W.map (Int.castRingHom ℚ)).Point ⧸ Submodule.torsion ℤ (W.map (Int.castRingHom ℚ)).Point))
    (points : Fin (finrank ℤ (W.map (Int.castRingHom ℚ)).Point) → (W.map (Int.castRingHom ℚ)).Point)
    (lifted : ∀ i, (Submodule.torsion ℤ (W.map (Int.castRingHom ℚ)).Point).mkQ (points i) = base i) :
    let P := fun i => points (finCongr (mordell_finrank (W.map (Int.castRingHom ℚ)).Point) i)
    ∃ (R : PowerSeries ℚ) (d : SigmaFormalChart (bernardiCurve W) R)
      (q : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p.val])
      (l : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val])
      (h : (W.map (Int.castRingHom ℚ)).Point → ℚ_[p.val]),
      (∀ᶠ A in comap (bernardiActualPoint W p.val) (𝓝 0),
        q A = bernardiActualLog W p.val d (bernardiActualPoint W p.val A)) ∧
      NormalizedLog p.val (RingHom.id ℚ_[p.val]) l ∧
      let R₀ := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R
      let norm := BernardiNormalized (bernardiHeight (bernardiLogValue l) bernardiX
        (fun B => bernardiSum R₀ (q B)))
      (∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, 0 < n → m ∣ n → ∀ A,
        q A = bernardiActualLog W p.val d (bernardiActualPoint W p.val (n • A)) / (n : ℚ_[p.val])) ∧
      (∀ q' : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p.val],
        (∀ᶠ A in comap (bernardiActualPoint W p.val) (𝓝 0),
          q' A = bernardiActualLog W p.val d (bernardiActualPoint W p.val A)) → q' = q) ∧
      ∃ hh : norm h, (∀ h', norm h' → h' = h) ∧
      ((∀ k : ℕ, 0 < k → ∃ m : ℕ, 0 < m ∧ k ∣ m ∧
        ((∀ A, q A = bernardiActualLog W p.val d (bernardiActualPoint W p.val (m • A)) / (m : ℚ_[p.val])) →
        ∃ (s : (Fin (finrank ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point))) → ℚ_[p.val]) (Ω : Matrix (Fin 2) (Fin 2) ℂ)
          (B : (Fin (finrank ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point))) → Fin 2 → ℂ) (γ : PairIndex (Fin (finrank ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point))) → ℂ),
        Ω.det = twistTau ∧
      let chi := fun i => cmZeta ((bernardiCurve W).map (algebraMap ℚ ℚ_[p.val])) R₀
        ((m : ℚ_[p.val]) * q (P i))
      let x := bernardiGridFrame l (bernardiSum (R₀ + C ((W.b₂ : ℚ_[p.val])/12))) bernardiX q P m chi s
      directionStageRun82 (fun j : PairIndex (Fin (finrank ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point))) => j.val.1) (fun j => j.val.2) Ω B γ p.val x)) →
      ∀ {L : Type} [Field L] [CharZero L] (incl : ℚ_[p.val] →ₐ[ℚ] L),
        SimultaneousDirections82 (W.map (Int.castRingHom ℚ)) q incl hh base points lifted ∧
        DirectionLocalFull (W.map (Int.castRingHom ℚ)) base points lifted incl q hh) := by
  intro P
  obtain ⟨R,d,q,l,h,eq,hl,mult,uniqueLog,hh,uniq,k,hk,indep⟩ :=
    chosen_direction_simultaneous82 W p hW lift e he ha a ht complexChart g cg dg f df hf hd curv fw base points lifted
  refine ⟨R,d,q,l,h,eq,hl,mult,uniqueLog,hh,uniq,?_⟩
  intro batches
  obtain ⟨n,hn,logEq⟩ := mult
  obtain ⟨m,hm,div,getBatch⟩ := batches (k*n) (Nat.mul_pos hk hn)
  obtain ⟨s,Ω,B,γ,hΩ,batch⟩ := getBatch (logEq m hm (dvd_trans (dvd_mul_left n k) div))
  have hU : Ω.adjugate.det ≠ 0 := by
    rw [twist_det Ω hΩ,twistTau]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  intro L _ _ incl
  exact indep m hm (dvd_trans (dvd_mul_right k n) div) s Ω.adjugate
    (fun i => (twistV Ω B i 0,twistV Ω B i 1)) (-γ) 1 1 one_ne_zero hU (chosenStage _ _ Ω B γ p.val _ batch) incl

#print axioms chosen_direction_joint_stage82
end Q484.Signed


