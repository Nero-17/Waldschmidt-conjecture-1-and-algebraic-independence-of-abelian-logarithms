import Q484.HeightFull.ChosenSignedFourActual
import Q484.HeightFull.ChosenGeneratorModels
namespace Q484.CompareFull.Split
open Q484.Main Q484.Stopping Q484.NodeVary Q484.QuantTheta
open Q484.Signed Q484.Local
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 14000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

open Q484.Arch Q484.Mixed Q484.ChartPhysical Q484.FourierCut Q484.Height Q484.Crystal MvPolynomial Matrix
variable {d : ℕ}
open Filter

open Q484.Height.MarkedProjection
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)
def chosenStageModelData {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (e : Fin d ≃ Col I J) (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ) (depth : ℕ)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hτ : U.det ≠ 0)
    (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v)) (power m : ℕ) [NeZero (m^(2*r))]
    (S : AddSubgroup ((Fin (2*r) → Fin d) → ZMod (m^(2*r)))) (D heightLoss : ℝ) : Prop :=
        ∀ [Nonempty (Fin ⌈(X m)^3⌉₊)]
    {F : Type} [Field F] [NumberField F]
    {E : ℝ} {target : Option ℝ} {K Cside C : ℝ}
    (σ : F →ₐ[ℚ] ℂ) (n g₂ : F) (hn : σ n ≠ 0)
    {L : ℕ} (hl₀ : 1 ≤ L) (hl₁ : L ≤ m^depth) (x : MarkParam I J → Fin L)
    (act : CoordinateAut (Col I J) (m^(2*r)))
    (σ₀ : F →+* ℂ) (ζ : F) (χ : (Multiplicative (Fin d → ZMod (m^(2*r)))) → (Multiplicative (Fin d → ZMod (m^(2*r)))) →* Fˣ)
    (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod (m^(2*r)))) (hroot : ζ ^ (m^(2*r)) = 1)
    (hχ : Function.Injective χ)
    (hval : ∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    {B₀ Terms : Type} {K₀ : B₀ → Type} (curve : EllipticChart K₀) (hg : σ g₂ = curve.g₂)
    (point : Multiplicative (Fin d → ZMod (m^(2*r))) → ChosenGenerator I J → F)
    (terms : BoundedFrequency d m → ℕ → Finset Terms)
    (q : BoundedFrequency d m → ℕ → Terms → MvPolynomial (ChosenGenerator I J) F)
    (index : ∀ u : BoundedFrequency d m, ∀ h, Terms → Fin h → MarkParam I J)
    (small : I → F) (cut : ℕ)
    (permG : Equiv.Perm (Multiplicative (Fin d → ZMod (m^(2*r)))))
    (T : Matrix (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))) (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))) F) (lift : BoundedFrequency d m → Matrix (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))) (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))) F)
    (bad : BoundedFrequency d m → Finset (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))))
    {c s₀ deleted : ℕ} (hbad : ∀ u, (bad u).card ≤ deleted)
    (ht : ((1-T).rank:ℝ)*(smoothR m)^31 ≤ (Fintype.card (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))):ℝ)*(2*(s₀:ℝ)))
    (hlift : ∀ u, ((lift u).rank:ℝ)*(smoothR m)^31 ≤ (deleted:ℝ)*(smoothR m)^31 + (Fintype.card (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))):ℝ)*(2*(c:ℝ)+2*(s₀:ℝ)))
    (hd : (deleted:ℝ)*(smoothR m)^31 ≤ Fintype.card (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))))
    (hc : 2+2*(c:ℝ)+4*(s₀:ℝ) ≤ smoothR m)
    
    (idx : Fin ((2*r)*(⌈(X m)^3⌉₊*d)) ≃ Fin (2*r) × (Fin ⌈(X m)^3⌉₊) × Fin d)
    (ℓ : ℕ) (hℓ : ℓ ≤ m^2) (hl : 0 < ℓ) (hs : 1 ≤ smoothR m)
    (hn' : ℓ * ⌊smoothR m⌋₊ ^ 40 ≤ m^(2*r)) (ha : (2:ℝ)^30 * (2*d+2:ℕ) ≤ K),
    let polys := fun u y k => jetCut ((chosenPsiSeries e row col (chosenGeneratorField n g₂) (point y)
      (terms u) (q u) (index u) k).layer small) cut
    let perm := productPerm d (jetOrder m) permG
    let op := fun u => waveShear perm (productJet (jetOrder m) (polys u))
    let repl := fun (_ : (Fin (2*r) × (Fin ⌈(X m)^3⌉₊))) u => eraseRows (bad u) (op u) * (waveShear perm T).map (MvPolynomial.C : F →+* MvPolynomial (MarkParam I J) F) + (lift u).map MvPolynomial.C
    let R := ⌊smoothR m⌋₊
    let P := (m:ℝ)*D^(2*exponent d (2*r))
    let P₁ := ↥((fullSelectionIndices (Fin (2*r)) ((Fin ⌈(X m)^3⌉₊) × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin (2*r) → (Fin ⌈(X m)^3⌉₊))
    let Jsize := ⌈(m:ℝ)*(smoothR m)^20⌉₊
    let H := Fintype.card (JetIndex (fullᶜ).card Jsize × (((P₁ → ZMod (m^(2*r))) ×
      ((Fin (2*r) × (Fin ⌈(X m)^3⌉₊)) → JetIndex d (jetOrder m))) × (Fin ((2*r)*(⌈(X m)^3⌉₊*d)) → Fin (m^(2*r)))))
    let labelsS := allowedLabels (Fin ⌈(X m)^3⌉₊) (S : Set ((Fin (2*r) → Fin d) → ZMod (m^(2*r))))

    let node := fun i => gridNode F (x i)
    let w := fun j : Fin (2*r) → Fin d => coefficients row col r f a F (e ∘ j)
    let M := ω • ((markedIncrementMatrix row col (fullPoint a (some x)) (σ n) hn Ω U hτ).submatrix e e)ᵀ
    let h₀ := fun j => eval node (w j)
    (3 * (ℓ * R ^ 40) : ℕ) ≤ P*(smoothR m)^Cside →
    let b := chosenGeneratorChart curve e σ.toRingHom n hn Ω U hτ
    let v := symbolDirections M
    ∀ (region : Set (Fin d → ℝ)) (η ρ δ B C₁ mass : ℝ) (D₁ H₁ bits : ℕ),
    ∀ (hB : 1 ≤ B) (hz : generatorBalls b region η ρ B)
    (hm : (((D₁:ℝ)+1)^Fintype.card (ChosenGenerator I J) * mass) * B^D₁ ≤ (2:ℝ)^H₁)
    (hη : 0 < η) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hu : ∀ x ∈ region, ∀ i, δ ≤ x i ∧ x i ≤ 1 - δ)
    (hl : 0 < ℓ) (hc : 1 ≤ C₁) (hcut : 8 * ((bits : ℝ) / ρ + 2 * bits / η) ≤ ℓ)
    (cost : (2 : ℝ) ^ H₁ * (C₁ * (2 * ℓ)) ^ (jetOrder m) * (4 * (ℓ : ℝ) + 1) ^ d ≤ 2 ^ bits)
    (hd : (jetOrder m) + d < bits) (hC : 2 * Real.pi ≤ C₁)
    (hdir : ∀ i, (∑ j, ‖v i j‖) * (2 * Real.pi) ≤ C₁) (hmass : 0 ≤ mass)
    (chart excluded : Finset ((Multiplicative (Fin d → ZMod (m^(2*r))))))
    (hc₀ : chart.card * R^40 ≤ Fintype.card ((Multiplicative (Fin d → ZMod (m^(2*r))))))
    (ht : excluded.card * R^40 ≤ Fintype.card ((Multiplicative (Fin d → ZMod (m^(2*r))))))
    (hε : (Fintype.card (JetIndex d (jetOrder m) × ((Multiplicative (Fin d → ZMod (m^(2*r)))))):ℝ)*(1/2:ℝ)^bits ≤ (2:ℝ)^(-(P*(smoothR m)^(target.elim 2 (fun t => max (E+3) t + 4)))))
    (hW : (2*(m:ℝ)^2+1)^d * 2^H₁ ≤ 2^(P*(smoothR m)^C))
    (htube : ∀ y ∉ excluded, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint y.toAdd)) regionᶜ)
    (hgrid : ∀ y ∉ chart, let u := act (y.toAdd ∘ e.symm)
      3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint (u ∘ e))) regionᶜ →
      let p := fun j => (Q484.FourierCut.gridPoint (residuePoint (u ∘ e)) j : ℂ)
      (∀ j, σ (point (permG y) j) = b p j) ∧
      ∀ i, curve.S (chosenArguments e (σ n) hn Ω U.det hτ p (chosenAxis i 0)) ≠ 0),
    (∀ u, let p := MvPolynomial.map (eval node) (chosenPsiCut (terms u) (q u) (index u) small cut)
          p.totalDegree ≤ D₁ ∧ (∀ j, ‖σ (p.coeff j)‖ ≤ mass)) →
    let state := Subtype labelsS × ((RetainedBox full m Jsize × ((Fin (2*r) × (Fin ⌈(X m)^3⌉₊)) → (Multiplicative (Fin d → ZMod (m^(2*r)))))) × ((Fin (2*r) × (Fin ⌈(X m)^3⌉₊)) → JetIndex d (jetOrder m)))
    ∃ g y, Four (relabelGroup g S) D heightLoss m y ∧
    LocalizedLetters D E target power (K+1) Cside C S g
      y σ.toRingHom state
      (fun z => (modelReplacement labelsS full m Jsize (jetOrder m) repl w (fun _ => χ) ζ divisionQ z).map (eval node))
      H (d^(2*r)*full.card) (m^(2*r)) (gridS (2*r) m)

theorem chosenStageModels {I J : Type} [Nonempty (MarkParam I J)] [Fintype I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (e : Fin d ≃ Col I J) (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ) (depth : ℕ)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hτ : U.det ≠ 0)
    (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v)) (hr : 0 < r)
    (v : I → ℂ × ℂ) (z : J → ℂ)
    (Φ : MarkPower I J r →L[ℂ] ℂ)
    (ha : aeval (fun j => (a j : ℂ)) f ≠ 0)
    (read : ∀ z, Φ (markedSample r U z) = U.det ^ r * aeval z f)
    {b : ℕ} (hb : 0 < b)
    (c : (Fin (2*r) → Col I J) → ℚ)
    (hc : Φ = continuousRationalFunctional ℂ c)
    (j seq q : ℕ → ℕ) (prime : ℕ) :
    let n := Fintype.card (MarkWord I J (2*r))
    let w := markNormalized row col 1 1 U v z 0 0
    let lvl := fun t => stageSize n (level b n t) (j t)
    let forms := fun t => stageForms (symmetryForms (Col I J) (2*r)) (pureCoordinates (2*r) w)
      (cutoff b t) (stageError n (level b n t)) (j t)
    let pool := scaledPool b j
    Tendsto lvl atTop atTop →
    (∀ᶠ t in atTop, ∀ i < j t, cutoff b t i ≤ ((2^((lvl t)^4) : ℕ) : ℤ) ∧
      stageError n (level b n t) i ≤ ((2:ℝ)^(2*(lvl t)^5))⁻¹) →
    MarkStable row col 1 1 r w (cutoff b) j (level b n) →
    (∀ᶠ t in atTop, markStopped r n w (cutoff b t) (level b n t) (j t)) →
    (∀ᶠ t in atTop, seq t = sampledIndex (forms t) (pool t) (q t) ∧
      ConditionedAt (fun _ : Fin (2*r) => (Col.scalar : Col I J)) (pureCoordinates (2*r) w)
        (forms t) (pool t) prime (2*r) (lvl t) (q t)) →
    let power := (chosenGeneratorModels e row col r f a depth Ω U hτ hU).choose
    ∀ᶠ t in atTop,
      let N := seq t ^ (2*r)
      let idx := Equiv.arrowCongr (Equiv.refl (Fin (2*r))) e
      letI : ∀ l : ↥(pool t), Fact l.val.Prime := fun l => ⟨(Finset.mem_filter.mp l.property).2⟩
      ∀ [NeZero (seq t ^ (2*r))] (hq : q t ∣ N) (hd : ∀ l : ↥(pool t), l.val ∣ N)
        (B : ∀ l : ↥(pool t), Submodule (ZMod l.val) (MarkWord I J (2*r) → ZMod l.val)),
        (∀ l : ↥(pool t), IsCompl (reducedEquationLattice l.val (forms t)) (B l)) →
        let S := samplingSubgroup (fun _ : Fin (2*r) => (Col.scalar : Col I J)) (pool t) hq hd B
        let S' := S.map (permute idx N).toAddMonoidHom
        let S := S'
        let D := (Q484.Scales.degree b t (j t) : ℝ)
        let heightLoss := ((2:ℝ)^Q484.Scales.count b t (j t))
        let m := seq t
        chosenStageModelData e row col r f a depth Ω U hτ hU power m S D heightLoss := by
  intro rank w lvl forms pool growth prev stable stop sample
  have hgen := chosenGeneratorModels e row col r f a depth Ω U hτ hU
  have htop : Tendsto seq atTop atTop := tendsto_atTop_mono' atTop (sample.mono (fun t h =>
    show lvl t ≤ seq t from h.1.symm ▸ h.2.2.2.2.1)) growth
  intro power
  filter_upwards [htop.eventually hgen.choose_spec,stage_four_signed_actual ω r hr row col U v z hτ f a Φ ha read depth hb e c hc j seq q prime growth prev stable stop sample] with t hm hf
  intro N idx nz hq hd B hcompl S₀ S' S D heightLoss m
  unfold chosenStageModelData
  intro _ F _ _ E target K Cside C σ n g₂ hn L hl₀ hl₁ x act σ₀ ζ χ hζ hroot hχ hval
    B₀ Terms K₀ curve hg point terms pol index small cut permG T lift bad c₀ s₀ deleted hbad ht hlift hd₁ hc₁ index₁ ℓ hℓ hl hs hn' hsize
    polys perm op repl R P P₁ full Jsize H labelsS node coeff M h₀ hside chart velocity region η ρ δ upper C₁ mass D₁ H₁ bits
    hB hz hmass₁ hη hρ hδ hu hl' hc' hcut cost hd' hC hdir hmass omitted excluded hc₀ ht' hε hW htube hgrid bound
  have ff := hf hq hd B hcompl
  exact hm (D:=D) (E:=E) (heightLoss:=heightLoss) (target:=target) (K:=K) (Cside:=Cside) (C:=C)
    σ n g₂ hn hl₀ hl₁ x act σ₀ ζ χ hζ hroot hχ hval curve hg point terms pol index small cut permG T lift bad
    hbad ht hlift hd₁ hc₁ (Nat.mul_pos (by decide) hr) S ff.1 index₁ ℓ hℓ hl hs hn' hsize hside
    region η ρ δ upper C₁ mass D₁ H₁ bits hB hz hmass₁ hη hρ hδ hu hl' hc' hcut cost hd' hC hdir hmass
    omitted excluded hc₀ ht' hε hW htube hgrid bound (ff.2 L hl₁ σ Ω hU x (σ n) hn)
#print axioms chosenStageModels
end Q484.CompareFull.Split

