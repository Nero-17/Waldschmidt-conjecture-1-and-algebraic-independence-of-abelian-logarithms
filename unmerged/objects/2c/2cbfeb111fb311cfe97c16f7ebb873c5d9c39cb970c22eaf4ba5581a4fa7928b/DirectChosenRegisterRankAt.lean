import Q484.HeightFull.ChosenMatrixBatchAt
import Q484.SignedFull.DirectChosenRegisterArchAt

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
theorem chosen_register_rank_scale_at [Nonempty (MarkParam I J)] {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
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
    ∀ {F : Type} [Field F] [NumberField F] (h m₀ N₂ s₀ : ℕ) [Algebra Base F]
    (x : ∀ v, MarkParam I J → receiveField F p place v)
    (d : ℕ) (hfield : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ BF*(m:ℝ)^eF)
    (hdGrid : d ≤ m^eD)
    {Index : Type} [Fintype Index] [DecidableEq Index] {width : ℕ} {W₀ R : ℝ} {S₁ : Type}
    (letters : ↥(primesOverFinset place (𝓞 F)) → S₁ → Matrix Index Index (MvPolynomial (MarkParam I J) F))
    (raw : S₁ → Matrix Index Index F) (digits : Fin (m₀*s₀) × Bool → ℤ → List S₁)
    (idx : Fin (m₀*s₀) × Bool → ℕ → ℤ) (wt : Fin (m₀*s₀) × Bool → ℕ → F)
    (c : Fin (m₀*s₀) × Bool → Matrix Index Index F) (x₀ : ℝ)
    (out : Word I J r → Matrix (sliceEndpoint h m₀ N₂ s₀) Index F) (input : Matrix Index (sliceEndpoint h m₀ N₂ s₀) F)
    {n deg len : ℕ} (hLen : t*d+1 ≤ m^D₁)
    (hdeg : n*(len*deg) + fixedDegree row col r f a ≤ d)
    (height : ℝ) (hh : 0 ≤ height)
    {D : Ideal (𝓞 F)}
    (hlen : ∀ wt : sliceWords m₀ s₀, (word wt).length ≤ n)
    (degBound : ∀ v t i j, (letters v t i j).totalDegree ≤ deg)

    (hl : ∀ t z, (digits t z).length ≤ len)
    (hletters : ∀ v t i j, gridIdealClear D (letters v t i j))
    (hwc : ∀ t j, j ∈ (waveIndices x₀) → IdealClears D (wt t j))
    (hcc : ∀ t i j, IdealClears D (c t i j))
    (ho : ∀ bb i j, IdealClears D (out bb i j))
    (hiDen : ∀ i j, IdealClears D (input i j))
    (hheight : Q484.Scales.precision ((α₁+α)/2) m (Δ i) / 3 ≤ height)
    (hDne : D ≠ ⊥)
    (bb M archM rawPrec : ℝ) (hbb : 0 ≤ bb) (hM : 0 ≤ M) (hdM : (deg:ℝ) ≤ archM)
    (hArch : ∀ v (σ : F →ₐ[ℚ] ℂ) q x, ∑ y, nodeMass σ 1 (letters v q x y) ≤ (2:ℝ)^archM)
    (hwArch : ∀ (σ : F →ₐ[ℚ] ℂ) t x,
      (∑ k ∈ (waveIndices x₀), ‖σ (wt t k)‖) + (∑ y, ‖σ (c t x y)‖) ≤ (2:ℝ)^bb)
    (hoArch : ∀ (σ : F →ₐ[ℚ] ℂ) i, (∑ q, ∑ x, ‖σ (out q i x)‖) ≤ (2:ℝ)^bb*((2:ℝ)^archM)^(len+1))
    (hiArch : ∀ (σ : F →ₐ[ℚ] ℂ) x k, ‖σ (input x k)‖ ≤ (2:ℝ)^bb*((2:ℝ)^archM)^(len+1))
    (hbb₁ : bb ≤ P₀*rad^cA) (harch₁ : archM ≤ P₀*rad^cA)
    (hprec : gridRawPrecision height (0+(bb+M*((len:ℝ)+1))*((n:ℝ)+2)) t ≤ rawPrec)
    (hw : ∀ v t j, j ∈ (waveIndices x₀) → ‖algebraMap F (receiveField F p place v) (wt t j)‖ ≤ (2:ℝ)^bb)
    (hcor : ∀ v t i j, ‖algebraMap F (receiveField F p place v) (c t i j)‖ ≤ (2:ℝ)^bb*((2:ℝ)^M)^(len+1))
    (pair : ∀ v l i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*rawPrec)) (algebraMap F (receiveField F p place v) (raw l i j))
      (eval (x v)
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
    (hn₁ : n ≤ d₀^k*⌈(X m)^3⌉₊^k*gridS k m) (hl₁₀ : len ≤ k*(k*(3*2^k))),
    let ops := fun t => (∑ j ∈ (waveIndices x₀), wt t j • ((digits t (idx t j)).map raw).prod) + c t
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
      x letters raw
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
    (hlen₀ : 1 ≤ len)
    (arch : ∀ φ : F →ₐ[L] ℂ, ∀ t, ((c t).map (φ.restrictScalars ℚ)).rank ≤ rank),
    ReceivingBatchAt (F:=F) row col r f a p place x U W Φ radius t d := by
  filter_upwards [chosen_register_arch_scale_at row col r f a scale hk hd hpositive initial hinitial
    eF eD D₁ BF cW ha he hb cA E hbA hcE hwE p place hα₁ U (L:=L),
    scale.m_top.eventually (U_pos k),
    (scale.U_R k 1 zero_lt_one).def (show (0:ℝ) < 1 by norm_num),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (((k*(k*(3*2^k)):ℕ):ℝ)+2))]
    with i recv hup hur hr
  intro m u t rad P₀ radius F _ _ h m₀ N₂ s₀ _ x d hfield hdGrid
    Index _ _ width W₀ R S₁ letters raw digits idx wt c x₀ out input n deg len hLen hdeg height hh
    D hlen degBound hl hletters hwc hcc ho hiDen hheight hDne
    bb M archM rawPrec hbb hM hdM hArch hwArch hoArch hiArch hbb₁ harch₁ hprec hw hcor pair hout hin _ _ _ _ imag hi _ fw hfa W Φ
    read polar modulus hmodulus v₁ z₁ hu₁ l₁ j₁ H₁ ε₁ hl₁ hk₁ hk₂ prev hW₁ stable hbits hn₁ hl₁₀
    ops Γ plane hs σ₀ w e grid hwidth size _ _ _ power heightLoss loss Cside C₁ z S hτ register models
    hsu hu rank hrank hradius hlen₀ arch
  have hP : 0 ≤ P₀ := by unfold P₀; positivity
  have hrlen : (len:ℝ)+2 ≤ rad := (add_le_add (Nat.cast_le.mpr hl₁₀) (le_refl _)).trans hr
  have hr₁ : 1 ≤ rad := by linarith [Nat.cast_nonneg (α:=ℝ) len]
  have hprad : ((m₀*s₀:ℕ):ℝ) ≤ rad := by
    refine (Nat.cast_le.mpr hsu).trans ?_
    simpa only [one_mul, Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _),
      abs_of_pos (smoothR_pos _)] using hur
  have hIndex : Nonempty Index := by
    by_contra h
    letI : IsEmpty Index := not_nonempty_iff.mp h
    obtain ⟨j,hj⟩ := (grid.control hup).1
    apply hj
    simp [sliceK, Matrix.mul_apply]
  have hprice : (2:ℝ)^bb*((2:ℝ)^archM)^(len+1) ≤ (2:ℝ)^(P₀*rad^E) := by
    rw [← Real.rpow_mul_natCast (by norm_num : 0 ≤ (2:ℝ)), ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_trans ?_
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr₁ hcE) hP))
    rw [Real.rpow_add (by linarith : 0 < rad), Real.rpow_one, ← mul_assoc]
    push_cast
    have h₁ := mul_le_mul_of_nonneg_right harch₁ (by positivity : 0 ≤ (len:ℝ)+1)
    have h₂ := mul_le_mul_of_nonneg_left hrlen (hbb.trans hbb₁)
    linarith only [h₁,h₂,hbb₁]
  have hbb₂ : (2:ℝ)^bb ≤ (2:ℝ)^(P₀*rad^E) :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀
      (Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) ((Nat.cast_nonneg _).trans hdM)))).trans hprice
  refine recv (F:=F) (Index:=Index) (S₁:=S₁)
    h m₀ N₂ s₀ x d hfield hdGrid letters raw digits idx wt c x₀ out input hLen hdeg height hh hlen degBound hl
    hletters hwc hcc ho hiDen hheight hDne bb M archM rawPrec hbb hM hdM
    hArch hwArch hoArch hiArch hbb₁ harch₁ hprec hw hcor pair hout hin imag hi fw hfa W Φ
    read polar modulus hmodulus v₁ z₁ hu₁ l₁ j₁ H₁ ε₁ hl₁ hk₁ hk₂ prev hW₁ stable hbits hn₁ hl₁₀
    plane hs σ₀ w e grid hwidth size power heightLoss loss Cside C₁ z S hτ register models
    hsu hu rank hrank hradius hlen₀ (by linarith) hprad ?_
  intro φ
  let σ := φ.restrictScalars ℚ
  refine ⟨arch φ, ?_, ?_, ?_, fun l j => (hiArch σ l j).trans hprice⟩
  · intro t j hj
    exact (Finset.single_le_sum (f := fun k => ‖σ (wt t k)‖)
      (fun _ _ => norm_nonneg _) hj).trans
      ((le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans
        ((hwArch σ t (Classical.choice hIndex)).trans hbb₂))
  · intro t l j
    exact (Finset.single_le_sum (f := fun k => ‖σ (c t l k)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
      ((le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans
        ((hwArch σ t l).trans hbb₂))
  · intro b l j
    exact (Finset.single_le_sum (f := fun k => ‖σ (out b l k)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
      ((Finset.single_le_sum (f := fun q => ∑ k, ‖σ (out q l k)‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ b)).trans
        ((hoArch σ l).trans hprice))

#print axioms chosen_register_rank_scale_at
end
end Q484.HeightGrid.Direct
