import Q484.SignedFull.DirectChosenDiscMultiplier
import Q484.SignedFull.DirectRegChosenSampled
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
theorem chosen_register_scale [Nonempty (MarkParam I J)] {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    {k d₀ : ℕ} (hk : 2 ≤ k) (hd : 0 < d₀) (hpositive : 0 < exponent d₀ k)
    (initial : ℕ → ℝ)
    (hinitial : ∀ c : ℝ, initial =o[atTop] (fun i => (auxU k (seq i):ℝ)^(-c)))
    (eF eD D₁ : ℕ) (BF cW : ℝ) {α b : ℝ} (ha : 0 < α)
    (he : α/2 ≤ 2*exponent d₀ k) (hb : 0 ≤ b) (cA E : ℝ) (hbA : cA+2 ≤ b)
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

    let A := (m:ℝ)*rad^(max cW 0 + 4)
    let precision := P₀*rad^(b+4+6)
    let radius := ((2:ℝ)^(m^4))⁻¹
    ∀ {F : Type} [Field F] [NumberField F] (h m₀ N₂ s₀ : ℕ) [Algebra Base F]
    (x : MarkParam I J → ℚ_[p])
    (d : ℕ) (hfield : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ BF*(m:ℝ)^eF)
    (hdGrid : d ≤ m^eD)
    {Index : Type} [Fintype Index] [DecidableEq Index] {width : ℕ} {W₀ R : ℝ} {S₁ : Type}
    (letters : ↥(primesOverFinset place (𝓞 F)) → S₁ → Matrix Index Index (MvPolynomial (MarkParam I J) F))
    (raw : S₁ → Matrix Index Index F) (digits : Fin (m₀*s₀) × Bool → ℤ → List S₁)
    (idx : Fin (m₀*s₀) × Bool → ℕ → ℤ) (wt : Fin (m₀*s₀) × Bool → ℕ → F)
    (c : Fin (m₀*s₀) × Bool → Matrix Index Index F) (x₀ : ℝ) (T : Finset ℕ) (hT : T = waveIndices x₀)
    (out : Word I J r → Matrix (sliceEndpoint h m₀ N₂ s₀) Index F) (input : Matrix Index (sliceEndpoint h m₀ N₂ s₀) F)
    {n deg len : ℕ} (hLen : t*d+1 ≤ m^D₁)
    (hdeg : n*(len*deg) + fixedDegree row col r f a ≤ d)
    (height : ℝ) (hh : 0 ≤ height)
    {D : Ideal (𝓞 F)}
    (hlen : ∀ wt : sliceWords m₀ s₀, (word wt).length ≤ n)
    (degBound : ∀ v t i j, (letters v t i j).totalDegree ≤ deg)

    (hl : ∀ t z, (digits t z).length ≤ len)
    (hletters : ∀ v t i j, gridIdealClear D (letters v t i j))
    (hwc : ∀ t j, j ∈ T → IdealClears D (wt t j))
    (hcc : ∀ t i j, IdealClears D (c t i j))
    (ho : ∀ bb i j, IdealClears D (out bb i j))
    (hiDen : ∀ i j, IdealClears D (input i j))
    (hheight : Q484.Scales.precision ((α₁+α)/2) m (Δ i) / 3 ≤ height)
    (hDne : D ≠ ⊥)
    (bb M archM rawPrec : ℝ) (hbb : 0 ≤ bb) (hM : 0 ≤ M) (hdM : (deg:ℝ) ≤ archM)
    (hArch : ∀ v (σ : F →ₐ[ℚ] ℂ) q x, ∑ y, nodeMass σ 1 (letters v q x y) ≤ (2:ℝ)^archM)
    (hwArch : ∀ (σ : F →ₐ[ℚ] ℂ) t x,
      (∑ k ∈ T, ‖σ (wt t k)‖) + (∑ y, ‖σ (c t x y)‖) ≤ (2:ℝ)^bb)
    (hoArch : ∀ (σ : F →ₐ[ℚ] ℂ) i, (∑ q, ∑ x, ‖σ (out q i x)‖) ≤ (2:ℝ)^bb*((2:ℝ)^archM)^(len+1))
    (hiArch : ∀ (σ : F →ₐ[ℚ] ℂ) x k, ‖σ (input x k)‖ ≤ (2:ℝ)^bb*((2:ℝ)^archM)^(len+1))
    (hbb₁ : bb ≤ P₀*rad^cA) (harch₁ : archM ≤ P₀*rad^cA)
    (hprec : gridRawPrecision height (0+(bb+M*((len:ℝ)+1))*((n:ℝ)+2)) t ≤ rawPrec)
    (hw : ∀ v t j, j ∈ T → ‖algebraMap F (receiveField F p place v) (wt t j)‖ ≤ (2:ℝ)^bb)
    (hcor : ∀ v t i j, ‖algebraMap F (receiveField F p place v) (c t i j)‖ ≤ (2:ℝ)^bb*((2:ℝ)^M)^(len+1))
    (pair : ∀ v l i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*rawPrec)) (algebraMap F (receiveField F p place v) (raw l i j))
      (eval ((algebraMap ℚ_[p] (receiveField F p place v)) ∘ x)
        (MvPolynomial.map (algebraMap F (receiveField F p place v)) (letters v l i j))))
    (hout : ∀ v letter i j, ‖algebraMap F (receiveField F p place v) (out letter i j)‖ ≤ (2:ℝ)^bb*((2:ℝ)^M)^(len+1))
    (hin : ∀ v i j, ‖algebraMap F (receiveField F p place v) (input i j)‖ ≤ (2:ℝ)^bb*((2:ℝ)^M)^(len+1))
    [Algebra L F] [FiniteDimensional L F] [IsScalarTower ℚ L F] [IsGalois L F]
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
    (hn₁ : n ≤ d₀^k*⌈(X m)^3⌉₊^k*gridS k m) (hl₁₀ : len ≤ k*(3*2^k)),
    let poly := fun (v : ↥(primesOverFinset place (𝓞 F))) t =>
        (∑ j ∈ T, (C (wt t j) : MvPolynomial (MarkParam I J) F) •
          sampledOps (letters v) digits idx t j) + (c t).map C
    let ops := fun t => (∑ j ∈ T, wt t j • ((digits t (idx t j)).map raw).prod) + c t
    ∀
    {Γ : Type*} (plane : PlanarInput Γ)
    (hs : 0 < m₀*s₀)
    (σ₀ : F →ₐ[ℚ] ℂ) (w : (Fin (m₀*s₀) → Fin 2) ≃ sliceWords m₀ s₀)
    (e : Fin width ≃ sliceData h m₀ N₂ s₀)
    (grid : GridInput σ₀ (sliceK ops word (directionEndpoint r out) input ∘ gridIndex w e) u (W₀*R))
    (hwidth : W₀*R ≤ (m:ℝ)*rad^cW)
    (size : ((m₀*s₀ : ℕ):ℝ) + Real.logb 2 (Fintype.card (sliceData h m₀ N₂ s₀)) ≤ (u:ℝ)/2)
    [Nonempty (↥(primesOverFinset place (𝓞 F)) × (MarkParam I J → Fin (t*d+1)) × (F →ₐ[L] ℂ))]

    [Nonempty (Fin ⌈(X m)^3⌉₊)] [NeZero (m^k)]
    (power : ℕ) (heightLoss loss Cside C₁ z : ℝ)
    (S : AddSubgroup ((Fin k → Fin d₀) → ZMod (m^k)))
    (hτ : ∀ a : L, σ₀ (algebraMap L F a) = algebraMap L ℂ a)
    (register : RealizedRegister (Base:=L) r m k d₀ power (Δ i:ℝ) heightLoss loss Cside C₁ E z (b+4+6)
      row col a h N₂ x₀ digits (receiveField F p place)
      (fun v => algebraMap F (receiveField F p place v))
      (fun v => (algebraMap ℚ_[p] (receiveField F p place v)) ∘ x) letters raw
      1 1 (fun _ => Equiv.refl Index) (fun _ _ => 0) 0 1 1 M rawPrec)
    (models : ∀ (v : ↥(primesOverFinset place (𝓞 F))) (j : MarkParam I J → Fin (t*d+1)) (g : F ≃ₐ[L] F),
      ∃ (g₀ : (Matrix (Fin d₀) (Fin d₀) (ZMod (m^k)))ˣ) (direction : (Fin k → Fin d₀) → ℂ),
        Four (relabelGroup g₀ S) (Δ i:ℝ) heightLoss m direction ∧
        Q484.CompareFull.Split.LocalizedLetters (Δ i:ℝ) E (some (b+4+6)) power loss Cside C₁ S g₀ direction
          (orbitEmbedding σ₀ g).toRingHom Index
          (fun q => (letters v q).map (eval (fun a => gridNode F (j a)))) h m₀ N₂ s₀)
    (hsu : m₀*s₀ ≤ u)
    (hu : ∀ t j, j ∈ waveIndices x₀ → |idx t j| ≤ (2 : ℤ)^(waveBit t) * ⌊x₀^3/2⌋₊)
    (rank : ℕ) (hrank : (rank:ℝ) ≤ initial i*Fintype.card Index) (hradius : x₀ = gridY m)
    (hlen₀ : 1 ≤ len) (hlrad : (len:ℝ) ≤ rad) (hprad : ((m₀*s₀:ℕ):ℝ) ≤ rad)
    (hA : A ≤ P₀*rad^E)
    (arch : ∀ φ : F →ₐ[L] ℂ,
      let B := (2:ℝ)^(P₀*rad^E)
      (∀ t, ((c t).map (φ.restrictScalars ℚ)).rank ≤ rank) ∧
      (∀ t j, j ∈ waveIndices x₀ → ‖φ.restrictScalars ℚ (wt t j)‖ ≤ B) ∧
      (∀ (v : ↥(primesOverFinset place (𝓞 F))) (j : MarkParam I J → Fin (t*d+1)) q l k,
        ‖φ.restrictScalars ℚ (eval (fun a => gridNode F (j a)) (letters v q l k))‖ ≤ B) ∧
      (∀ t l k, ‖φ.restrictScalars ℚ (c t l k)‖ ≤ B) ∧
      (∀ b l j, ‖φ.restrictScalars ℚ (out b l j)‖ ≤ B) ∧
      (∀ l j, ‖φ.restrictScalars ℚ (input l j)‖ ≤ B)),
    ReceivingBatch row col r f a p x U W Φ radius t d := by
  filter_upwards [chosen_disc_multiplier_scale row col r f a scale hk hd hpositive initial hinitial
    eF eD D₁ BF cW ha he hb cA hbA p place hα₁ U (L:=L),
    regChosenSampled r row col a U f scale hpositive D₁ E (b+4+6)] with i recv reg
  intro m u t rad P₀ A precision radius F _ _ h m₀ N₂ s₀ _ x d hfield hdGrid
    Index _ _ width W₀ R S₁ letters raw digits idx wt c x₀ T hT out input n deg len hLen hdeg height hh
    D hlen degBound hl hletters hwc hcc ho hiDen hheight hDne
    bb M archM rawPrec hbb hM hdM hArch hwArch hoArch hiArch hbb₁ harch₁ hprec hw hcor pair hout hin _ _ _ _ imag hi _ fw hfa W Φ
    read polar modulus hmodulus v₁ z₁ hu₁ l₁ j₁ H₁ ε₁ hl₁ hk₁ hk₂ prev hW₁ stable hbits hn₁ hl₁₀
    poly ops Γ plane hs σ₀ w e grid hwidth size _ _ _ power heightLoss loss Cside C₁ z S hτ register models
    hsu hu rank hrank hradius hlen₀ hlrad hprad hA arch
  obtain ⟨⟨v,j,φ⟩⟩ := (inferInstance : Nonempty (↥(primesOverFinset place (𝓞 F)) ×
    (MarkParam I J → Fin (t*d+1)) × (F →ₐ[L] ℂ)))
  obtain ⟨g,direction,_,hlocal⟩ := models v j (AlgEquiv.refl)
  refine recv (F:=F) (Index:=Index) (S₁:=S₁) (Y₀:=Index)
    h m₀ N₂ s₀ x d hfield hdGrid letters raw digits idx wt c T out input hLen hdeg height hh hlen degBound hl
    hletters hwc hcc ho hiDen hheight hDne bb M archM rawPrec hbb hM hdM
    hArch hwArch hoArch hiArch hbb₁ harch₁ hprec hw hcor pair hout hin imag hi fw hfa W Φ
    read polar modulus hmodulus v₁ z₁ hu₁ l₁ j₁ H₁ ε₁ hl₁ hk₁ hk₂ prev hW₁ stable hbits hn₁ hl₁₀
    plane hs σ₀ w e grid hwidth size hlocal hsu ?_
  intro scalar hscl P
  have heq : T = waveIndices x₀ := hT
  unfold P poly
  rw [heq]
  refine reg (Base:=L) power heightLoss loss Cside C₁ z h N₂ x₀ digits (receiveField F p place)
    (fun v => algebraMap F (receiveField F p place v))
    (fun v => (algebraMap ℚ_[p] (receiveField F p place v)) ∘ x) letters raw M rawPrec
    register σ₀ hτ (primesOverFinset place (𝓞 F)) id modulus hmodulus hu₁ (t*d+1)
    (Nat.succ_pos _) hLen S models scalar out input wt c idx hu rank len (initial i) hl hrank hradius hlen₀
    hlrad hprad ?_
  intro ψ
  obtain ⟨r₀,w₁,o₁,c₁,out₁,in₁⟩ := arch ψ
  exact ⟨r₀,w₁,o₁,c₁,(hscl _).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hA),out₁,in₁⟩

#print axioms chosen_register_scale
end
end Q484.HeightGrid.Direct
