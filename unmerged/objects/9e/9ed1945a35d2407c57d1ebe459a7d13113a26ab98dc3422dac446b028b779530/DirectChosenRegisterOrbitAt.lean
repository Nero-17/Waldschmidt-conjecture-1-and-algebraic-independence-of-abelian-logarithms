import Q484.HeightFull.ChosenMatrixBatchAt
import Q484.SignedFull.DirectChosenRegisterRankAt

import Q484.SignedFull.DirectOrbitPrices
namespace Q484.HeightGrid.Direct
open Q484.Signed Q484.Upper Q484.Smooth Q484.Compression Q484.Division IsDedekindDomain Q484.Height NumberField Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor Q484.Spectral MvPolynomial
noncomputable section
variable {I J F : Type} [Field F] [NumberField F]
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
theorem chosen_register_orbit_scale_at [Nonempty (MarkParam I J)] {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    {k d₀ : ℕ} (hk : 2 ≤ k) (hd : 0 < d₀) (hpositive : 0 < exponent d₀ k)
    (initial : ℕ → ℝ)
    (hinitial : ∀ c : ℝ, initial =o[atTop] (fun i => (auxU k (seq i):ℝ)^(-c)))
    (eF eD D₁ : ℕ) (BF cW : ℝ) {α b : ℝ} (ha : 0 < α)
    (he : α/2 ≤ 2*exponent d₀ k) (hb : 0 ≤ b) (cA E : ℝ) (hbA : cA+2 ≤ b)
    (hcE : cA+1 ≤ E) (hwE : max cW 0 + 4 ≤ E)
    {Base : Type} [Field Base] [NumberField Base]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    [(Ideal.span {(p : ℤ)}).IsMaximal] {α₁ : ℝ} (hα₁ : α < α₁)
    (U : Matrix (Fin 2) (Fin 2) ℂ) {L : Type} [Field L] [NumberField L] [Algebra L ℂ] :
    ∀ᶠ i in atTop,
    let m := seq i
    let u := auxU k m
    let t := u^100
    let rad := smoothR m
    let P₀ := (m:ℝ)*(Δ i:ℝ)^(2*exponent d₀ k)

    let radius := ((2:ℝ)^(m^4))⁻¹

    ∀ {F : Type} [Field F] [NumberField F] [Algebra Base F]
    [Algebra L F] [FiniteDimensional L F] [IsScalarTower ℚ L F] [IsGalois L F]
    [Fintype (F ≃ₐ[L] F)] {event : (F ≃ₐ[L] F) → Prop}
    {W₀ R prec : ℝ} (o : OrbitStream event u m eF W₀ R prec),
    let bits := o.P+u+(2*u+2*o.M+(⌈W₀⌉₊+u+1)+1)+4
    let dyadic : Ideal (𝓞 F) := Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}
    ∀ (x : ∀ v, MarkParam I J → receiveField F p place v)
    (d : ℕ) (hfield : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ BF*(m:ℝ)^eF)
    (hdGrid : d ≤ m^eD)

    (letters : ↥(primesOverFinset place (𝓞 F)) → o.Ξ → Matrix o.X o.X (MvPolynomial (MarkParam I J) F))
    {n deg len : ℕ} (hLen : t*d+1 ≤ m^D₁)
    (hdeg : n*(len*deg) + fixedDegree row col r f a ≤ d)
    (height : ℝ) (hh : 0 ≤ height)
    {D : Ideal (𝓞 F)}
    (hlen : ∀ wt : sliceWords o.n o.l, (word wt).length ≤ n)
    (degBound : ∀ v t i j, (letters v t i j).totalDegree ≤ deg)

    (hl : ∀ t z, (o.digits t z).length ≤ len)
    (hletters : ∀ v t i j, gridIdealClear D (letters v t i j))

    (hclear : D ≤ dyadic^2)
    (hheight : Q484.Scales.precision ((α₁+α)/2) m (Δ i) / 3 ≤ height)
    (hDne : D ≠ ⊥)
    (M archM rawPrec : ℝ) (hM : 0 ≤ M) (hdM : (deg:ℝ) ≤ archM)
    (hArch : ∀ v (σ : F →ₐ[ℚ] ℂ) q x, ∑ y, nodeMass σ 1 (letters v q x y) ≤ (2:ℝ)^archM)

    (hbb₁ : 20*W₀ ≤ P₀*rad^cA) (harch₁ : archM ≤ P₀*rad^cA)
    (hprec : gridRawPrecision height (0+(20*W₀+M*((len:ℝ)+1))*((n:ℝ)+2)) t ≤ rawPrec)

    (pair : ∀ v l i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*rawPrec)) (algebraMap F (receiveField F p place v) (o.Z l i j))
      (eval (x v)
        (MvPolynomial.map (algebraMap F (receiveField F p place v)) (letters v l i j))))

    (imag : L) (hi : imag ^ 2 = -1)
    [DecidablePred (pairedProlongation (F := F) L)]
    (fw : Q484.Local.complexBallApproximation F)
    (hfa : aeval (fun i => (a i : ℂ)) f ≠ 0)
    (W : Submodule ℂ (MarkPower I J r)) (Φ : MarkPower I J r →L[ℂ] ℂ)
    (read : ∀ z, Φ (markedSample r U z) = U.det ^ r * aeval z f)
    (polar modulus : ℂ) (hmodulus : modulus ≠ 0) (v₁ : I → ℂ × ℂ) (z₁ : J → ℂ)
    (hu₁ : U.det ≠ 0) (l₁ j₁ : ℕ) (H₁ : ℕ → ℤ) (ε₁ : ℕ → ℝ)
    (hl₁ : stageCutoff r row col polar modulus U v₁ z₁ hmodulus hu₁ f a Φ hfa read D₁ ≤ l₁)
    (hk₁ : l₁ ≤ m) (hk₂ : m ≤ 2*l₁)
    (prev : ∀ i < j₁, H₁ i ≤ ((2^(l₁^4) : ℕ) : ℤ) ∧ ε₁ i ≤ ((2:ℝ)^(2*l₁^5))⁻¹)
    (hW₁ : W = markedStage r (markNormalized row col polar modulus U v₁ z₁ 0 0) H₁ ε₁ j₁)
    (stable : ∀ idx c, ∀ x ∈ W, tensorAction (2*r) (markMatrix row col polar modulus idx c) x ∈ W)
    (hbits : normalizedLogNorm D / Real.log 2 ≤ P₀*rad^b)
    (hn₁ : n ≤ d₀^k*⌈(X m)^3⌉₊^k*gridS k m) (hl₁₀ : len ≤ k*(k*(3*2^k))),

    ∀ {Γ : Type*} (plane : PlanarInput Γ)
    (hwidth : W₀*R ≤ (m:ℝ)*rad^cW)
    (size : ((o.n*o.l : ℕ):ℝ) + Real.logb 2 (Fintype.card (sliceData o.H o.n o.N₀ o.l)) ≤ (u:ℝ)/2)
    [Nonempty (↥(primesOverFinset place (𝓞 F)) × (MarkParam I J → Fin (t*d+1)) × (F →ₐ[L] ℂ))]

    [Nonempty (Fin ⌈(X m)^3⌉₊)] [NeZero (m^k)]
    (power : ℕ) (heightLoss loss Cside C₁ z : ℝ)
    (S : AddSubgroup ((Fin k → Fin d₀) → ZMod (m^k)))
    (hτ : ∀ a : L, o.τ (algebraMap L F a) = algebraMap L ℂ a)
    (register : RealizedRegister (Base:=L) r m k d₀ power (Δ i:ℝ) heightLoss loss Cside C₁ E z (b+4+6)
      row col a o.H o.N₀ o.x o.digits (receiveField F p place)
      (fun v => algebraMap F (receiveField F p place v))
      x letters o.Z
      1 1 (fun _ => Equiv.refl o.X) (fun _ _ => 0) 0 1 1 M rawPrec)
    (models : ∀ (v : ↥(primesOverFinset place (𝓞 F))) (j : MarkParam I J → Fin (t*d+1)) (g : F ≃ₐ[L] F),
      ∃ (g₀ : (Matrix (Fin d₀) (Fin d₀) (ZMod (m^k)))ˣ) (direction : (Fin k → Fin d₀) → ℂ),
        Four (relabelGroup g₀ S) (Δ i:ℝ) heightLoss m direction ∧
        Q484.CompareFull.Split.LocalizedLetters (Δ i:ℝ) E (some (b+4+6)) power loss Cside C₁ S g₀ direction
          (orbitEmbedding o.τ g).toRingHom o.X
          (fun q => (letters v q).map (eval (fun a => gridNode F (j a)))) o.H o.n o.N₀ o.l)
    (hsu : o.n*o.l ≤ u)

    (hrank : (o.r:ℝ) ≤ initial i*Fintype.card o.X) (hradius : o.x = gridY m)
    (hlen₀ : 1 ≤ len),
    ReceivingBatchAt (F:=F) row col r f a p place x U W Φ radius t d := by
  filter_upwards [chosen_register_rank_scale_at row col r f a scale hk hd hpositive initial hinitial
    eF eD D₁ BF cW ha he hb cA E hbA hcE hwE p place hα₁ U (L:=L)] with i recv
  intro m u t rad P₀ radius F _ _ _ _ _ _ _ _ event W₀ R prec o bits dyadic x d hfield hdGrid
    letters n deg len hLen hdeg height hh D hlen degBound hl hletters hclear hheight hDne
    M archM rawPrec hM hdM hArch hbb₁ harch₁ hprec pair imag hi _ fw hfa W Φ
    read polar modulus hmodulus v₁ z₁ hu₁ l₁ j₁ H₁ ε₁ hl₁ hk₁ hk₂ prev hW₁ stable hbits hn₁ hl₁₀
    Γ plane hwidth size _ _ _ power heightLoss loss Cside C₁ z S hτ register models
    hsu hrank hradius hlen₀
  obtain ⟨idx,hu,wt,hwc,hwa,c,total,input,rk,hcc,ho,hiDen,hca,hoa,hia,⟨grid⟩⟩ := orbit_endpoint o
  let out : Word I J r → Matrix (sliceEndpoint o.H o.n o.N₀ o.l) o.X F :=
    fun b => if b = (fun _ => .scalar) then total else 0
  have hdirection : directionEndpoint r out = total := by
    unfold directionEndpoint out
    rw [Finset.sum_eq_single_of_mem (fun _ => .scalar) (Finset.mem_univ _)]
    · simp [pureCoordinates,direction,rawFrame]
    · intro b _ hb'
      simp [hb']
  obtain ⟨hwArch,hoArch,hiArch,hout,hw,hcor,hin⟩ :=
    orbit_endpoint_prices (I:=I) (J:=J) r o p place len ((Nat.cast_nonneg _).trans hdM)
      hM wt c total input hwc hcc ho hiDen hwa hca hoa hia
  have hsub : D ≤ dyadic := hclear.trans (Ideal.pow_le_self (by norm_num))
  have hleft : ∀ b l j, IdealClears D (out b l j) := by
    intro b l j
    unfold out
    split
    · exact (ho l j).restrict hsub
    · intro z _
      exact ⟨0,by simp⟩
  have hbb : 0 ≤ 20*W₀ := mul_nonneg (by norm_num) ((Nat.cast_nonneg _).trans o.hMW)
  refine recv (F:=F) (Index:=o.X) (S₁:=o.Ξ)
    o.H o.n o.N₀ o.l x d hfield hdGrid letters o.Z o.digits idx wt c o.x out input hLen hdeg height hh hlen degBound hl
    hletters (fun t j _ => (hwc t j).restrict hsub) (fun t l j => (hcc t l j).restrict hclear)
    hleft (fun i j => (hiDen i j).restrict hsub) hheight hDne (20*W₀) M archM rawPrec hbb hM hdM
    hArch hwArch hoArch hiArch hbb₁ harch₁ hprec hw hcor pair hout hin imag hi fw hfa W Φ
    read polar modulus hmodulus v₁ z₁ hu₁ l₁ j₁ H₁ ε₁ hl₁ hk₁ hk₂ prev hW₁ stable hbits hn₁ hl₁₀
    plane o.hs o.τ (reverseBitsEquiv (o.n*o.l)) o.dataEquiv ?_ hwidth size
    power heightLoss loss Cside C₁ z S hτ register models hsu hu o.r hrank hradius hlen₀
    (fun φ t => rk t (φ.restrictScalars ℚ).toRingHom)
  rw [hdirection]
  exact grid

#print axioms chosen_register_orbit_scale_at
end
end Q484.HeightGrid.Direct
