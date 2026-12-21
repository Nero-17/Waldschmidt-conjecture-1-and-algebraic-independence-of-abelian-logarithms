import Q484.HeightFull.ChosenStageRegisterAuto
import Q484.SignedFull.DirectExpandedDegree
namespace Q484.HeightGrid.Direct
open Q484.Signed Q484.Upper Q484.Smooth Q484.Compression Q484.Division IsDedekindDomain Q484.Height NumberField Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor Q484.Spectral MvPolynomial
noncomputable section
variable {I J : Type}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]
variable (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)



open Q484.Corners Q484.General Q484.TraceFull Q484.ExtensionsFull Q484.MovingCompare Q484.TraceNext Q484.CompareFull Q484.Quant Q484.Scales Filter Asymptotics
set_option maxHeartbeats 12500000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
open Q484.Signed.Direct
open Q484.ReceivingFull
set_option backward.isDefEq.respectTransparency true
include row col r f a in
theorem chosenStageExpanded {seq degrees : ℕ → ℕ} (scale : PaperScale seq degrees)
    {k d₀ : ℕ} (hk : 2 ≤ k) (hdim : 0 < d₀) (ha : 0 < exponent d₀ k)
    (loss : ℝ) (power : ℕ) {heightLoss : ℕ → ℝ}
    (hloss : ∀ᶠ i in atTop, 1 ≤ heightLoss i)
    (hlog : (fun i => Real.log (heightLoss i)) =o[atTop] (fun i => Real.log (degrees i : ℝ)))
    (b Emin : ℝ) (u₀ : ℕ) :
    ∃ (C₁ z E : ℝ) (v₀ : ℕ) (Cside : ℝ), Emin ≤ E ∧ 154 ≤ v₀ ∧
      ((u₀+v₀+v₀+50:ℕ):ℝ) ≤ Cside ∧ ((u₀+50:ℕ):ℝ) ≤ C₁ ∧
      max (E+3) (b+4+6) + 4 ≤ ((u₀+v₀:ℕ):ℝ) ∧ C₁ ≤ z ∧ 6*z+1 ≤ E ∧
    ∀ cA : ℝ, ∀ᶠ i in atTop,
    let m := seq i
    let Δ := degrees i
    let d := m^3
    let len := k*(k*(3*2^k))
    let archM := ((m:ℝ)*(Δ:ℝ)^(2*exponent d₀ k))*(smoothR m)^cA
    ∀ (eF C : ℕ) (BF cM α₁ : ℝ),
    let W₀ := (m:ℝ)*(smoothR m)^((C+130:ℕ):ℝ)
    ∀
    {Base : Type} [Field Base] [NumberField Base]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    [(Ideal.span {(p : ℤ)}).IsMaximal] (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
    {E₀ : Type} [Field E₀] [CharZero E₀] (x : MarkParam I J → E₀) (initial : ℝ)
    {F : Type} [Field F] [NumberField F] [Algebra Base F]
    [Algebra L F] [FiniteDimensional L F] [IsScalarTower ℚ L F] [IsGalois L F]
    [Fintype (F ≃ₐ[L] F)] {Ξ Y : Type} [Fintype Y] [DecidableEq Y]
    {prec : ℝ} (Z : Ξ → Matrix Y Y F)
    (o : DirectOrbitWave L (auxU k m) m eF W₀ (smoothR m) prec Z)
    (hfield : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ BF*(m:ℝ)^eF)

    (incl : ∀ v : ↥(primesOverFinset place (𝓞 F)), E₀ →+* receiveField F p place v)
    (letters : ↥(primesOverFinset place (𝓞 F)) → Ξ → Matrix Y Y (MvPolynomial (MarkParam I J) F))
    {deg : ℕ}
    {den : Ideal (𝓞 F)}
    (degBound : ∀ v t i j, (letters v t i j).totalDegree ≤ deg)

    (hl : ∀ t z, (o.digits t z).length ≤ len)
    (hletters : ∀ v t i j, gridIdealClear den (letters v t i j))

    (hden : den ≠ ⊥)
    (M : ℝ) (hM : 0 ≤ M) (hdM : (deg:ℝ) ≤ archM)
    (hArch : ∀ v (σ : F →ₐ[ℚ] ℂ) q x, ∑ y, nodeMass σ 1 (letters v q x y) ≤ (2:ℝ)^archM)

    (hbb₁ : 20*W₀ ≤ ((m:ℝ)*(Δ:ℝ)^(2*exponent d₀ k))*(smoothR m)^cA)
    (hM₀ : M ≤ (m:ℝ)*(smoothR m)^cM)

    (pair : ∀ v l i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*(Q484.Scales.precision α₁ m Δ))) (algebraMap F (receiveField F p place v) (Z l i j))
      (eval (incl v ∘ x)
        (MvPolynomial.map (algebraMap F (receiveField F p place v)) (letters v l i j))))

    [DecidablePred (pairedProlongation (F := F) L)]
    (fw : Q484.Local.complexBallApproximation F)
    (hdenCost : normalizedLogNorm den / Real.log 2 ≤ ((m:ℝ)*(Δ:ℝ)^(2*exponent d₀ k))*(smoothR m)^cA)
    (hn₁ : o.n ≤ d₀^k*⌈(X m)^3⌉₊^k) (hl₀ : o.l = gridS k m)
    {Γ : Type} (plane : PlanarInput Γ)
    (size : ((o.n*o.l : ℕ):ℝ) + Real.logb 2 (Fintype.card (sliceData o.H o.n o.N₀ o.l)) ≤ ((auxU k m):ℝ)/2)
    [Nonempty (↥(primesOverFinset place (𝓞 F)) × (MarkParam I J → Fin ((auxU k m)^100*d+1)) × (F →ₐ[L] ℂ))]

    [Nonempty (Fin ⌈(X m)^3⌉₊)] [NeZero (m^k)]
    (S : AddSubgroup ((Fin k → Fin d₀) → ZMod (m^k)))
    (hτ : ∀ a : L, o.τ (algebraMap L F a) = algebraMap L ℂ a)
    {H length N₀ : ℕ}
    (hH : o.H = H) (hn : o.n = length) (hN : o.N₀ = N₀)
    (models : ∀ (v : ↥(primesOverFinset place (𝓞 F))) (g : F ≃ₐ[L] F)
      {grid : ℕ}, 1 ≤ grid → grid ≤ m^5 → ∀ j : MarkParam I J → Fin grid,
      ∃ (g₀ : (Matrix (Fin d₀) (Fin d₀) (ZMod (m^k)))ˣ) (direction : (Fin k → Fin d₀) → ℂ),
        Four (relabelGroup g₀ S) (Δ:ℝ) (heightLoss i) m direction ∧
        Q484.CompareFull.Split.LocalizedLetters (Δ:ℝ) E (some (b+4+6)) power (loss+1) Cside C₁ S g₀ direction
          (orbitEmbedding o.τ g).toRingHom Y
          (fun q => (letters v q).map (eval (fun a => gridNode F (j a)))) H length N₀ (gridS k m))
    (hrank : (o.r:ℝ) ≤ initial*Fintype.card Y) (hradius : o.x = gridY m),
    ChosenOrbitDataAt row col r f a k d₀ eF 3 BF ((C+131:ℕ):ℝ) cM cA E b α₁ p place L x m Δ initial := by
  obtain ⟨C₁,z,E,v₀,Cside,hEmin,hv,hside,hC,htarget,hCz,hE,reg⟩ :=
    chosenStageRegisterAuto row col r f a scale hk hdim ha loss power hloss hlog b Emin u₀ 3
  refine ⟨C₁,z,E,v₀,Cside,hEmin,hv,hside,hC,htarget,hCz,hE,?_⟩
  intro cA
  filter_upwards [reg, eventual_expanded_degree scale hk d₀ (fixedDegree row col r f a) cA] with i run est
  intro m Δ d len archM eF C BF cM α₁ W₀ Base _ _ p _ place _ _ _ L _ _ _ E₀ _ _ x initial F _ _ _ _ _ _ _ _
    Ξ Y _ _ prec Z o hfield incl letters deg den degBound hl hletters hden
    M hM hdM hArch hbb₁ hM₀ pair _ fw hdenCost hn₁ hl₀ Γ plane sz
    _ _ _ S hτ H length N₀ hH hn hN models hrank hradius
  have hn' : o.n*o.l ≤ d₀^k*⌈(X m)^3⌉₊^k*gridS k m := by rw [hl₀]; exact Nat.mul_le_mul_right _ hn₁
  have hdeg := (est hn' (le_refl len) hdM (le_refl archM)).1
  have hwidth : W₀*smoothR m ≤ (m:ℝ)*(smoothR m)^((C+131:ℕ):ℝ) := by
    unfold W₀
    rw [Real.rpow_natCast, Real.rpow_natCast, mul_assoc, ← pow_succ]
  have hk' : 0 < k := by omega
  have hlen₀ : 1 ≤ len := by change 0 < len; unfold len; positivity
  have hP : 0 ≤ Q484.Scales.precision α₁ m Δ := by unfold Q484.Scales.precision; positivity
  exact run eF BF ((C+131:ℕ):ℝ) cM cA α₁ p place L x initial Z o d hfield le_rfl incl letters hdeg
    (fun wt => (word_length wt).le) degBound hl hletters hden M archM hM hdM hArch hbb₁ le_rfl hM₀
    pair fw hdenCost hn' le_rfl plane hwidth sz hP S hτ hH hn hN hl₀ models hrank hradius hlen₀
#print axioms chosenStageExpanded
end
end Q484.HeightGrid.Direct
