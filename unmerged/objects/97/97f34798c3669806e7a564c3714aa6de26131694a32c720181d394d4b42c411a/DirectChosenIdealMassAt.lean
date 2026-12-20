import Q484.HeightFull.ChosenMatrixBatchAt
import Q484.SignedFull.DirectSampledPricedBounds
import Q484.SignedFull.DirectChosenTraceAt

import Q484.SignedFull.DirectChosenBudget
import Q484.HeightFull.ChosenIdealPricedAt

import Q484.SignedFull.DirectIdealCost
import Q484.SignedFull.DirectGridIdeal
namespace Q484.HeightGrid.Direct
open Q484.Signed Q484.Upper Q484.Smooth Q484.Compression Q484.Division IsDedekindDomain Q484.Height NumberField Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor Q484.Spectral MvPolynomial
noncomputable section
variable {I J F : Type} [Field F] [NumberField F]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]
variable (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)



open Q484.Corners Q484.General Q484.TraceFull Q484.ExtensionsFull Q484.MovingCompare Q484.TraceNext Q484.CompareFull Q484.Quant Q484.Scales Filter Asymptotics
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
open Q484.Signed.Direct
theorem chosen_ideal_mass_scale_at [Nonempty (MarkParam I J)] {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    {k d₀ : ℕ} (hk : 2 ≤ k) (hd : 0 < d₀) (hpositive : 0 < exponent d₀ k)
    (initial : ℕ → ℝ)
    (hinitial : ∀ c : ℝ, initial =o[atTop] (fun i => (auxU k (seq i):ℝ)^(-c)))
    (eF eD D₁ : ℕ) (BF cW : ℝ) {α b : ℝ} (ha : 0 < α)
    (he : α/2 ≤ 2*exponent d₀ k) (hb : 0 ≤ b)
    (U : Matrix (Fin 2) (Fin 2) ℂ) {L : Type} [Field L] [NumberField L] [Algebra L ℂ] :
    ∀ᶠ i in atTop,
    let m := seq i
    let u := auxU k m
    let t := u^100
    let q := upperQ α m (Δ i)
    let rad := smoothR m
    let P₀ := (m:ℝ)*(Δ i:ℝ)^(2*exponent d₀ k)

    let precision := P₀*rad^(b+4+6)
    let radius := ((2:ℝ)^(m^4))⁻¹
    ∀ {F : Type} [Field F] [NumberField F] (h m₀ N₂ s₀ : ℕ) {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (x : ∀ v, MarkParam I J → receiveField F p place v)
    (d : ℕ) (hfield : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ BF*(m:ℝ)^eF)
    (hdGrid : d ≤ m^eD)
    {Index : Type} [Fintype Index] [DecidableEq Index] {width : ℕ} {W₀ R : ℝ} {S₁ : Type}
    (letters : ↥(primesOverFinset place (𝓞 F)) → S₁ → Matrix Index Index (MvPolynomial (MarkParam I J) F))
    (raw : S₁ → Matrix Index Index F) (digits : Fin (m₀*s₀) × Bool → ℤ → List S₁)
    (idx : Fin (m₀*s₀) × Bool → ℕ → ℤ) (wt : Fin (m₀*s₀) × Bool → ℕ → F)
    (c : Fin (m₀*s₀) × Bool → Matrix Index Index F) (T : Finset ℕ)
    (z : F) (out : Word I J r → Matrix (sliceEndpoint h m₀ N₂ s₀) Index F) (input : Matrix Index (sliceEndpoint h m₀ N₂ s₀) F)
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
    (hcDen : IdealClears D z)
    (hDne : D ≠ ⊥)
    (A bb M archM rawPrec : ℝ) (hA : 0 ≤ A) (hbb : 0 ≤ bb) (hM : 0 ≤ M) (hdM : (deg:ℝ) ≤ archM)
    (hArch : ∀ v (σ : F →ₐ[ℚ] ℂ) q x, ∑ y, nodeMass σ 1 (letters v q x y) ≤ (2:ℝ)^archM)
    (hwArch : ∀ (σ : F →ₐ[ℚ] ℂ) t x,
      (∑ k ∈ T, ‖σ (wt t k)‖) + (∑ y, ‖σ (c t x y)‖) ≤ (2:ℝ)^bb)
    (hzArch : ∀ σ : F →ₐ[ℚ] ℂ, ‖σ z‖ ≤ (2:ℝ)^A)
    (hoArch : ∀ (σ : F →ₐ[ℚ] ℂ) i, (∑ q, ∑ x, ‖σ (out q i x)‖) ≤ (2:ℝ)^bb*((2:ℝ)^archM)^(len+1))
    (hiArch : ∀ (σ : F →ₐ[ℚ] ℂ) x k, ‖σ (input x k)‖ ≤ (2:ℝ)^bb*((2:ℝ)^archM)^(len+1))
    (hsizeArch : A+(bb+archM*((len:ℝ)+1))*((n:ℝ)+2) ≤ P₀*rad^b)
    (hprec : gridRawPrecision height (0+(bb+M*((len:ℝ)+1))*((n:ℝ)+2)) t ≤ rawPrec)
    (hw : ∀ v t j, j ∈ T → ‖algebraMap F (receiveField F p place v) (wt t j)‖ ≤ (2:ℝ)^bb)
    (hcor : ∀ v t i j, ‖algebraMap F (receiveField F p place v) (c t i j)‖ ≤ (2:ℝ)^bb*((2:ℝ)^M)^(len+1))
    (hz : ∀ v, ‖algebraMap F (receiveField F p place v) z‖ ≤ (2:ℝ)^(0:ℝ))
    (pair : ∀ v l i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*rawPrec)) (algebraMap F (receiveField F p place v) (raw l i j))
      (eval (x v)
        (MvPolynomial.map (algebraMap F (receiveField F p place v)) (letters v l i j))))
    (hout : ∀ v letter i j, ‖algebraMap F (receiveField F p place v) (out letter i j)‖ ≤ (2:ℝ)^bb*((2:ℝ)^M)^(len+1))
    (hin : ∀ v i j, ‖algebraMap F (receiveField F p place v) (input i j)‖ ≤ (2:ℝ)^bb*((2:ℝ)^M)^(len+1))
    (ev : Ideal (𝓞 F) → ℕ)
    (den : ↥(primesOverFinset place (𝓞 F)) → 𝓞 F) (hden : ∀ v, den v ∈ v.val ^ ev v.val)
    (hheight : ∀ v, 1 ≤ ‖algebraMap F (receiveField F p place v)
      (algebraMap (𝓞 F) F (den v))‖ * (2 : ℝ)^height)
    (hz₀ : z ≠ 0)
    (hc : discCost (enlargedIdeal q (primesOverFinset place (𝓞 F)) ev) +
      (∑ σ : F →ₐ[ℚ] ℂ, Real.logb 2 ‖σ (z^t)‖) / (Module.finrank ℚ F : ℝ) ≤ -(q : ℝ))
    [Algebra L F] [FiniteDimensional L F]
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
    (hgrid : Real.logb 2 (gridDenominator row col r f a:ℝ) ≤ P₀*rad^b)
    (hfactors : ((3+(len+1)*n:ℕ):ℝ) ≤ (u:ℝ)),
    let poly := fun (v : ↥(primesOverFinset place (𝓞 F))) t =>
        (∑ j ∈ T, (C (wt t j) : MvPolynomial (MarkParam I J) F) •
          sampledOps (letters v) digits idx t j) + (c t).map C
    let ops := fun t => (∑ j ∈ T, wt t j • ((digits t (idx t j)).map raw).prod) + c t
    let P := gridPolynomial (primesOverFinset place (𝓞 F)) poly z word out input
    let mat := z • sliceMatrix ops word (directionEndpoint r out) input
    ∀
    (hint : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → m ∉ (primesOverFinset place (𝓞 F)) →
      ∀ i j, mat i j ∈ (Q484.Upper.nodeRing F) m)
    {Γ : Type*} (plane : PlanarInput Γ)
    (hs : 0 < m₀*s₀)
    (σ₀ : F →ₐ[ℚ] ℂ) (w : (Fin (m₀*s₀) → Fin 2) ≃ sliceWords m₀ s₀)
    (e : Fin width ≃ sliceData h m₀ N₂ s₀)
    (grid : GridInput σ₀ (sliceK ops word (directionEndpoint r out) input ∘ gridIndex w e) u (W₀*R))
    (hwidth : W₀*R ≤ (m:ℝ)*rad^cW)
    (size : ((m₀*s₀ : ℕ):ℝ) + Real.logb 2 (Fintype.card (sliceData h m₀ N₂ s₀)) ≤ (u:ℝ)/2)
    [Nonempty (↥(primesOverFinset place (𝓞 F)) × (MarkParam I J → Fin (t*d+1)) × (F →ₐ[L] ℂ))]
    {E₀ : ℝ} {target : Option ℝ} {power : ℕ} {K₀ Cside C₀ : ℝ}
    {S : AddSubgroup ((Fin k → Fin d₀) → ZMod (m^k))}
    {g : (Matrix (Fin d₀) (Fin d₀) (ZMod (m^k)))ˣ}
    {direction : (Fin k → Fin d₀) → ℂ}
    {Ξ F₀ : Type} [Field F₀] {τ : F₀ →+* ℂ}
    {Y₀ : Type} [Fintype Y₀] [DecidableEq Y₀] {letters₀ : Ξ → Matrix Y₀ Y₀ F₀}
    (hlocal : Q484.CompareFull.Split.LocalizedLetters (Δ i:ℝ) E₀ target power K₀ Cside C₀ S g direction τ Y₀ letters₀ h m₀ N₂ s₀)
    (hreg : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ (j : MarkParam I J → Fin (t*d+1)) (φ : F →ₐ[L] ℂ)
        (y : MarkPower I J r), ‖y‖ ≤ chosenGridBound r U f a (t*d+1) →
        ∃ ca ci : ℕ, physicalTileShape m (Δ i:ℝ) d₀ k ca ci ∧
        RegisterModel (Fin h) (Fin ci) h m₀ N₂ s₀ ca (m^11)
          ⌊(Fintype.card Y₀:ℝ)/stationWeight (smoothR m) (initial i)⌋₊
          ((2:ℝ)^((m:ℝ)^12)) ((2:ℝ)^((m:ℝ)^12)) ((2:ℝ)^(-precision))
          (Matrix.of fun l z => correctedSite row col r a (φ.restrictScalars ℚ)
            U modulus hmodulus (canonicalFrame U hu₁) hu₁ j (P v l z) y)), ReceivingBatchAt (F:=F) row col r f a p place x U W Φ radius t d := by
  have hk' : 0 < k := by omega
  filter_upwards [chosen_trace_scale_at row col r f a scale hk hd hpositive initial hinitial eF eD D₁ BF cW ha he hb U (L:=L),
    chosen_station_scale scale hk' ha he hb (Module.finrank ℚ L),
    chosen_sampled_budget scale hk' ha cW eF BF,
    ((U_top hk').comp scale.m_top).eventually (eventually_ge_atTop 2)] with i recv st budget hu
  intro m u t q rad P₀ precision radius F _ _ h m₀ N₂ s₀ Base _ _ _ p _ place _ _ x d hfield hdGrid
    Index _ _ width W₀ R S₁ letters raw digits idx wt c T z out input n deg len hLen hdeg height hh
    D hlen degBound hl hletters hwc hcc ho hiDen hcDen hDne
    A bb M archM rawPrec hA hbb hM hdM hArch hwArch hzArch hoArch hiArch hsizeArch hprec hw hcor hz pair hout hin ev den hden hheight hz₀ hc _ _ imag hi _ fw hfa W Φ
    read polar modulus hmodulus v₁ z₁ hu₁ l₁ j₁ H₁ ε₁ hl₁ hk₁ hk₂ prev hW₁ stable hbits hgrid hfactors
    poly ops P mat hint Γ plane hs σ₀ w e grid hwidth size _ E₀ target power K₀ Cside C₀ S g direction Ξ F₀ _ τ Y₀ _ _ letters₀ hlocal hreg
  let jetDegree := n*(len*deg)

  obtain ⟨hjet,hP⟩ := sampled_priced_bounds (primesOverFinset place (𝓞 F)) letters digits idx wt c T
    z word out input hlen hl hA hbb hdM hArch hwArch hzArch hoArch hiArch hsizeArch
  let gain := P₀*rad^(b+4)
  obtain ⟨_,_,_,hqcost,hP₁,hr,htρ,hg,hbase,hcost,_⟩ := st
  have ht : 0 < t := pow_pos (show 0 < u from lt_of_lt_of_le (by decide : 0 < 2) hu) _
  have hρ : 8 ≤ rad := hr
  have huOne : 1 ≤ (u:ℝ) := Nat.one_le_cast.mpr (le_trans (by decide : 1 ≤ 2) hu)
  have hu₂ : (u:ℝ)^100 ≤ rad := by simpa only [t,u,Nat.cast_pow] using htρ
  have hmW : 0 ≤ (m:ℝ)*rad^cW := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by linarith only [hρ]) _)
  have hqg : (q:ℝ) ≤ gain/3 := by
    rw [sub_self, Real.rpow_zero,mul_one] at hcost
    change 3*(q:ℝ) ≤ gain at hcost
    linarith only [hcost]
  have fieldCost := (budget F hfield (p:=0) (n:=0) (t:=1) (by decide : 0 < 1) (by decide : 0 < 1)
    (by decide : 0 < 1) (by decide : 0 < 1) (by decide : 0 < 1) (by decide : 0 < 1) (by decide : 0 < 1)
    (by simpa using hmW) (by simpa using hmW)
    (by simpa using (show (3:ℝ) ≤ u from (show (3:ℝ) ≤ (3+(len+1)*n:ℕ) by exact_mod_cast Nat.le_add_right _ _).trans hfactors))
    (by simpa using one_le_pow₀ huOne (n:=100)) hqg).1
  have hw₀ : 0 ≤ P₀*rad^b := mul_nonneg (show 0 ≤ P₀ from zero_le_one.trans hP₁) (Real.rpow_nonneg (by linarith only [hρ]) _)
  have hwide : 5*(u:ℝ)^101*(P₀*rad^b) ≤ gain/3 := by
    have hur : (u:ℝ) ≤ rad := le_trans (by simpa using pow_le_pow_right₀ huOne (show 1 ≤ 100 by decide)) hu₂
    have hu₃ : (u:ℝ)^101 ≤ rad^2 := by rw [pow_succ, sq]; exact mul_le_mul hu₂ hur (by positivity) (by linarith only [hρ])
    have hsq : 15 ≤ rad^2 := by nlinarith only [hρ]
    have hpow : 15*(u:ℝ)^101 ≤ rad^4 := by
      rw [show (4:ℕ) = 2+2 by decide,pow_add]
      exact mul_le_mul hsq hu₃ (by positivity) (sq_nonneg _)
    unfold gain
    rw [Real.rpow_add (by linarith only [hρ] : 0 < rad),show rad^(4:ℝ) = rad^4 by norm_cast]
    linarith only [mul_le_mul_of_nonneg_right hpow hw₀]
  obtain ⟨hpowD,denCost⟩ := sampled_ideal_cost hDne huOne hw₀ hbits hgrid hfactors (show (t:ℝ) ≤ (u:ℝ)^100 by simp only [t,Nat.cast_pow,le_refl]) hwide
  have hrad : 2 ≤ rad := le_trans (by norm_num : (2:ℝ) ≤ 8) hr
  have heta : (2:ℝ)^(-2*(gain*rad^(5:ℝ))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (mul_nonneg hg.le (Real.rpow_nonneg (by linarith only [hrad]) _)))
  have hclear := gridPolynomialIdeal (m:=m₀) (s:=s₀) (I:=I) (J:=J) (r:=r) (D:=D) (len:=len) (n:=n)
    (primesOverFinset place (𝓞 F)) letters digits idx wt c T z word out input
    hletters hl hwc hcc hcDen hlen ho hiDen
  have res := receive_batch_of_ideal_priced_grid_at (L:=L) row col r f a p place x t d letters raw digits idx wt c T
    z word out input jetDegree hdeg height hh hlen degBound le_rfl hl (D^(3+(len+1)*n)) hpowD
    hclear 0 bb M rawPrec (by norm_num) hbb hM hprec hw hcor hz pair hout hin q ev den hden hheight
    (z^t) (pow_ne_zero _ hz₀) hc imag hi gain rad 1 1 5 gain hg hrad hbase (by rw [sub_self,Real.rpow_zero,mul_one]) fw U hfa W Φ radius
    read polar modulus hmodulus v₁ z₁ hu₁ D₁ l₁ m j₁ H₁ ε₁ hl₁ hk₁ hk₂ hLen prev hW₁ stable le_rfl _ (by positivity) heta
    ht fieldCost hqg denCost ((2:ℝ)^(-precision)) (by positivity)
  exact recv (F:=F) (Y₀:=Y₀) (E₀:=E₀) (target:=target) (power:=power) (K₀:=K₀) (Cside:=Cside)
    (C₀:=C₀) (S:=S) (g:=g) (direction:=direction) (Ξ:=Ξ) (F₀:=F₀) (τ:=τ) (letters:=letters₀)
    h m₀ N₂ s₀ p place x d hfield hdGrid P jetDegree hjet hLen mat (z^t) W Φ modulus hmodulus hu₁ res hP hint plane hs
    ops (directionEndpoint r out) input σ₀ w e grid hwidth z hz₀ rfl rfl size hlocal hreg

#print axioms chosen_ideal_mass_scale_at
end
end Q484.HeightGrid.Direct
