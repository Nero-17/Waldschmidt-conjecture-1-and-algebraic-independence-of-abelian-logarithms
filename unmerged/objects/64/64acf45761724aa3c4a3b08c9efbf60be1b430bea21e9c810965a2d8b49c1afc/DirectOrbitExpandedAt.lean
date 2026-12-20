import Q484.HeightFull.ChosenOrbitDataAt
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
theorem chosenOrbitExpandedAt {seq Δ₀ : ℕ → ℕ} (scale : PaperScale seq Δ₀)
    {k : ℕ} (hk : 2 ≤ k) (d₀ eF C : ℕ) (BF cM cA E b α₁ : ℝ)
    {Base : Type} [Field Base] [NumberField Base]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    [(Ideal.span {(p : ℤ)}).IsMaximal] (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
    {E₀ : Type} [Field E₀] [CharZero E₀] (x : MarkParam I J → E₀) :
    ∀ᶠ i in atTop, let m := seq i
    let Δ := Δ₀ i
    let d := m^3
    let len := k*(k*(3*2^k))
    let W₀ := (m:ℝ)*(smoothR m)^((C+130:ℕ):ℝ)
    let archM := ((m:ℝ)*(Δ:ℝ)^(2*exponent d₀ k))*(smoothR m)^cA
    ∀ {initial : ℝ} {F : Type} [Field F] [NumberField F] [Algebra Base F]
    [Algebra L F] [FiniteDimensional L F] [IsScalarTower ℚ L F] [IsGalois L F]
    [Fintype (F ≃ₐ[L] F)] {event : (F ≃ₐ[L] F) → Prop}
    {prec : ℝ} (o : OrbitStream event (auxU k m) m eF W₀ (smoothR m) prec)
    (hfield : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ BF*(m:ℝ)^eF)


    (incl : ∀ v : ↥(primesOverFinset place (𝓞 F)), E₀ →+* receiveField F p place v)
    (letters : ↥(primesOverFinset place (𝓞 F)) → o.Ξ → Matrix o.X o.X (MvPolynomial (MarkParam I J) F))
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

    (pair : ∀ v l i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*(Q484.Scales.precision α₁ m Δ))) (algebraMap F (receiveField F p place v) (o.Z l i j))
      (eval (incl v ∘ x)
        (MvPolynomial.map (algebraMap F (receiveField F p place v)) (letters v l i j))))

    (imag : L) (hi : imag ^ 2 = -1)
    [DecidablePred (pairedProlongation (F := F) L)]
    (fw : Q484.Local.complexBallApproximation F)
    (hdenCost : normalizedLogNorm den / Real.log 2 ≤ ((m:ℝ)*(Δ:ℝ)^(2*exponent d₀ k))*(smoothR m)^cA)
    (hn : o.n ≤ d₀^k*⌈(X m)^3⌉₊^k) (hl₀ : o.l = gridS k m)
    {Γ : Type} (plane : PlanarInput Γ)
    (size : ((o.n*o.l : ℕ):ℝ) + Real.logb 2 (Fintype.card (sliceData o.H o.n o.N₀ o.l)) ≤ ((auxU k m):ℝ)/2)
    [Nonempty (↥(primesOverFinset place (𝓞 F)) × (MarkParam I J → Fin ((auxU k m)^100*d+1)) × (F →ₐ[L] ℂ))]

    [Nonempty (Fin ⌈(X m)^3⌉₊)] [NeZero (m^k)]
    (power : ℕ) (heightLoss loss Cside C₁ z : ℝ)
    (S : AddSubgroup ((Fin k → Fin d₀) → ZMod (m^k)))
    (hτ : ∀ a : L, o.τ (algebraMap L F a) = algebraMap L ℂ a)
    (register : RealizedRegister (Base:=L) r m k d₀ power (Δ:ℝ) heightLoss loss Cside C₁ E z (b+4+6)
      row col a o.H o.N₀ o.x o.digits (receiveField F p place)
      (fun v => algebraMap F (receiveField F p place v))
      (fun v => incl v ∘ x) letters o.Z
      1 1 (fun _ => Equiv.refl o.X) (fun _ _ => 0) 0 1 1 M (Q484.Scales.precision α₁ m Δ))
    (models : ∀ (v : ↥(primesOverFinset place (𝓞 F))) (j : MarkParam I J → Fin ((auxU k m)^100*d+1)) (g : F ≃ₐ[L] F),
      ∃ (g₀ : (Matrix (Fin d₀) (Fin d₀) (ZMod (m^k)))ˣ) (direction : (Fin k → Fin d₀) → ℂ),
        Four (relabelGroup g₀ S) (Δ:ℝ) heightLoss m direction ∧
        Q484.CompareFull.Split.LocalizedLetters (Δ:ℝ) E (some (b+4+6)) power loss Cside C₁ S g₀ direction
          (orbitEmbedding o.τ g).toRingHom o.X
          (fun q => (letters v q).map (eval (fun a => gridNode F (j a)))) o.H o.n o.N₀ o.l)

    (hrank : (o.r:ℝ) ≤ initial*Fintype.card o.X) (hradius : o.x = gridY m),
    ChosenOrbitDataAt row col r f a k d₀ eF 3 BF ((C+131:ℕ):ℝ) cM cA E b α₁
      p place L x m Δ initial := by
  filter_upwards [eventual_expanded_degree scale hk d₀ (fixedDegree row col r f a) cA] with i est
  intro m Δ d len W₀ archM initial F _ _ _ _ _ _ _ _ event prec o hfield incl letters deg den
  intro degBound hl hletters hden M hM hdM hArch hbb₁ hM₀ pair imag hi _ fw hdenCost hn hl₀ Γ plane size
  intro _ _ _ power heightLoss loss Cside C₁ z S hτ register models hrank hradius
  have hn₁ : o.n*o.l ≤ d₀^k*⌈(X m)^3⌉₊^k*gridS k m := by rw [hl₀]; exact Nat.mul_le_mul_right _ hn
  have hdeg := (est hn₁ (le_refl len) hdM (le_refl archM)).1
  have hwidth : W₀*smoothR m ≤ (m:ℝ)*(smoothR m)^((C+131:ℕ):ℝ) := by
    unfold W₀
    rw [Real.rpow_natCast, Real.rpow_natCast, mul_assoc, ← pow_succ]
  have hsu : o.n*o.l ≤ auxU k m := by
    have hcard : 1 ≤ (Fintype.card (sliceData o.H o.n o.N₀ o.l):ℝ) := by
      exact_mod_cast (Fintype.card_pos (α:=sliceData o.H o.n o.N₀ o.l))
    have hlog := Real.logb_nonneg (by norm_num : (1:ℝ)<2) hcard
    exact Nat.cast_le (α:=ℝ) |>.mp ((le_add_of_nonneg_right hlog).trans
      (size.trans (half_le_self (Nat.cast_nonneg _))))
  have hk' : 0 < k := by omega
  have hlen₀ : 1 ≤ len := by change 0 < len; unfold len; positivity
  exact ChosenOrbitDataAt.mk (F:=F) (den:=den) o d hfield le_rfl incl letters hdeg
    (fun wt => (word_length wt).le) degBound hl hletters hden M archM hM hdM hArch hbb₁ le_rfl hM₀
    pair imag hi fw hdenCost hn₁ le_rfl plane hwidth size power heightLoss loss Cside C₁ z S hτ
    register models hsu hrank hradius hlen₀
#print axioms chosenOrbitExpandedAt
end
end Q484.HeightGrid.Direct
