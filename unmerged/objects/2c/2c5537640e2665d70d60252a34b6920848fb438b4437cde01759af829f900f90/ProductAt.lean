import Q484.QuantFull.PhysicalAt
import Q484.MixedFull.ProductBeforeLift
namespace Q484.QuantTheta
open Q484.Mixed Q484.Local Q484.Division
open Q484.CompareFull Q484.Main
open Q484.TraceNext Q484.OnePlaceFull
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Matrix Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

open Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 16384


open NumberField

open Q484.Stopping

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 30000000
open Q484.PositiveSection
variable {ι L₀ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField L₀] [CharZero L₀] [IsUltrametricDist L₀] {r t : ℕ} {E : ℝ} {x₀ : ι → L₀}

open Q484.OneEquation Q484.ChartPhysical Q484.FourierCut Q484.Arch
set_option linter.unusedVariables false
def ProductDivisionAt (seq : QuantitativeInput r t E x₀) (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
    (M : ℕ → ℕ) (D : ℕ → ℕ) (d p : ℕ) [Fact p.Prime] (ιe : Fin d ≃ Letter ι) (E₀ z K₀ C₀ accuracy : ℝ)
    (b₀ cGrid : ℝ) (u T C : ℝ) (i₀ : ℕ)
    (K : Type) [Field K] [NumberField K] [Algebra L K] [FiniteDimensional L K]
    (v₀ : Ideal (𝓞 L)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (point : ∀ v, ι → receiveField K p v₀ v)
    (τ : ℂ) (U₀ : Matrix ι ι ℂ) (v₁ : ι → ℂ)
    : Prop :=
    let k := Fintype.card ι * r
    let m := M i₀
    let N := m ^ k
    let β := Fin ⌈X m^3⌉₊
    let R := smoothR m
    let J₀ := jetOrder m
    let slots := k*(⌈X m^3⌉₊*d)
    let U := fun _ : Fin k => ((periodDiagonal τ U₀ * jetMatrix v₁).submatrix ιe ιe)ᵀ
    let G := Multiplicative (Fin d → ZMod N)
    ∀ [NeZero N] [Nonempty β]
    (σ₀ : K →ₐ[ℚ] ℂ)
    (ζ : K) (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod N)) (hroot : ζ ^ N = 1)
    (left : Fin k × β → BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    {bad : ℕ} (hbad : (bad:ℝ) ≤ C*(R^30)⁻¹*Fintype.card (JetIndex d J₀ × G))
    (hleft : ∀ χ : G → G →* Kˣ, (∀ x y, (χ x y : K) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
      ∀ r w, ∃ L' E' : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (left r w).map σ₀.toRingHom = frequencyIdeal σ₀.toRingHom (fun _ => χ) divisionQ divisionQ_bijective (fun a => U a.1) J₀ r w + L' + E' ∧
      L'.rank ≤ bad ∧ ∀ i j, ‖E' i j‖ ≤ (2:ℝ)^(-((m:ℝ)*R^T)))
    (hjoint : jointEnvelope (K := K) (fun z => ∃ r w i j, left r w i j = z)
      ((m:ℝ)*R^u*Real.log 2))
    (hsize : ∀ r w (τ : K →+* ℂ) i j, ‖τ (left r w i j)‖ ≤ (2:ℝ)^((m:ℝ)*R^u)),
    let scale := (m:ℝ)*(D i₀:ℝ)^((1+seq.θ)*exponent d k)
    let sz := ⌊scale*R^cGrid⌋₊+1
    let places := primesOverFinset v₀ (𝓞 K)
    let Kv := receiveField K p v₀
    let embed := fun v => algebraMap K (receiveField K p v₀ v)
    ∀ (hZ : ∀ v r w a b, ‖embed v (left r w a b)‖ ≤ (2:ℝ)^((m:ℝ)*R^u)),
    let I := JetIndex d J₀ × G
    let Ω := (Fin k × β) × BoundedFrequency d m
    let limit := scale*R^(b₀-1)
    ∀ (W : Type) [Fintype W] [DecidableEq W]
    (e : I ≃ JetIndex d J₀ × W) (shift : Ideal (𝓞 K) → Equiv.Perm W)
    (a b : Ω → W → (Fin d → ℕ) → K)
    (P Q : Ω → W → (Fin d → ℕ) → MvPolynomial ι K)
    (proj trim : Matrix (JetIndex d J₀ × W) (JetIndex d J₀ × W) K)
    (except : ↥places → Ω → Finset W) (deleted D₁ D₂ : ℕ)
    (H cost A B ε δ : ℝ)
    (hD : D₁+D₂ ≤ ⌊scale*R^b₀⌋₊) (herr : max (ε*B) (A*δ) ≤ (2:ℝ)^(-40*scale))
    (hp : ∀ u y j, (∑ i, j i) ≤ J₀ → (P u y j).totalDegree ≤ D₁)
    (hq : ∀ u y j, (∑ i, j i) ≤ J₀ → (Q u y j).totalDegree ≤ D₂)
    (hbad : ∀ v u, Fintype.card (JetIndex d J₀) * (except v u).card ≤ deleted)
    (hH : 0 ≤ H) (hlim : H ≤ limit) (hcost : cost ≤ limit),
    let Y := JetIndex d J₀ × W
    let π₀ := fun v => productPerm d J₀ (shift v)
    let Z := fun u => productJet J₀ (fun y => jetConvolution (a u y) (b u y))
    let raw := fun u => productJet J₀ (fun y => jetConvolution (P u y) (Q u y))
    let φ := fun v => (MvPolynomial.eval (point v)).comp (MvPolynomial.map (embed v))
    let sample := fun (v : ↥places) u => ((waveShear (π₀ v.val) (raw u)).map
      (MvPolynomial.map (embed v))).map (MvPolynomial.eval (point v))
    (∀ v u y, y ∉ except v u → ∀ j, (∑ i, j i) ≤ J₀ →
      ‖embed v (a u y j) - φ v (P u (shift v.val y) j)‖ ≤ ε ∧
      ‖φ v (P u (shift v.val y) j)‖ ≤ A) →
    (∀ v u y, y ∉ except v u → ∀ j, (∑ i, j i) ≤ J₀ →
      ‖embed v (b u y j) - φ v (Q u (shift v.val y) j)‖ ≤ δ ∧
      ‖embed v (b u y j)‖ ≤ B) →
    (∀ v u i j, ‖embed v ((Z u * proj) i j)‖ ≤ (2:ℝ)^H) →
    (∀ u (σ : K →+* ℂ) i j d,
      ‖σ (((raw u * trim.map (MvPolynomial.C : K →+* MvPolynomial ι K) : Matrix Y Y (MvPolynomial ι K)) i j).coeff d)‖ ≤ (2:ℝ)^limit) →
    jointEnvelope (K := K) (fun z => ∃ u i j d,
      ((raw u * trim.map (MvPolynomial.C : K →+* MvPolynomial ι K) : Matrix Y Y (MvPolynomial ι K)) i j).coeff d = z) cost →
    (∀ v u i j, ‖(sample v u * (waveShear (π₀ v.val) trim).map (embed v)) i j‖ ≤ (2:ℝ)^H) →
    let perm := fun v => (e.trans (π₀ v)).trans e.symm
    let raw' := fun u => (raw u).submatrix e e
    ∀ (hproj : ∀ r w, left r w = (Z (r,w) * proj).submatrix e e)
    (base extra : ℝ) (hsplit : K₀ = base + extra)
    (ℓ a₀ a₁ : ℕ) (hl : 0 < ℓ) (hs : 1 ≤ R)
    (hn : ℓ * ⌊R⌋₊^40 ≤ N) (ha : (2:ℝ)^30*a₀ ≤ base) (ha₁ : (2:ℝ)^30*a₁ ≤ extra)
    (hb : (deleted + (1-proj).rank + 2*(1-trim).rank)*⌊R⌋₊^31 ≤ a₁ * Fintype.card I)
    (hside : (3 * (ℓ * ⌊R⌋₊^40) : ℕ) ≤ scale*R^C₀)
    (node : ∀ v ∈ places, ∀ (i : ι → Fin sz) (φ : K →ₐ[L] ℂ),
      let x := fun a => ((i a).val : ℤ)
      let M := fun _ : Fin k =>
        ((periodDiagonal τ U₀ * jetMatrix (fun a => (x a : ℂ))).submatrix ιe ιe)ᵀ
      let left : Fin k × β → BoundedFrequency d m → Matrix I I K := fun r w => (waveShear (perm v) (raw' (r,w))).map (MvPolynomial.eval (fun a => (x a : K)))
      let I₀ := JetIndex d J₀ × (Fin d → Fin N)
      ∃ g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ,
    (∀ (r : Fin k × β) (u : BoundedFrequency d m),
      let basis := signedColumns (jetOrder m) (fun x : G => gridPoint (residuePoint (g.val.mulVec x.toAdd)))
        (symbolDirections (M r.1)) (frequency (N := m^k) (fun i : JetIndex d (jetOrder m) => i.val))
      ∃ (inv : Matrix I₀ I ℂ) (err : Matrix I I ℂ) (B Z : Matrix I₀ I₀ ℂ),
      inv * basis = 1 ∧
      inv * ((left r u).map φ.toRingHom - err) * basis = B + Z ∧
      (∀ x y, frequencyBox ℓ ⌊smoothR m⌋₊ x ≠ frequencyBox ℓ ⌊smoothR m⌋₊ y → B x y = 0) ∧
      Z.rank * ⌊smoothR m⌋₊^31 ≤ a₀ * Fintype.card I ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ (2:ℝ)^(-(scale*(smoothR m)^(max (E₀+3) accuracy + 4))) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ 2^(scale*(smoothR m)^C₀))), False


theorem productDivision_of_physical (seq : QuantitativeInput r t E x₀) (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
    (M : ℕ → ℕ) (D : ℕ → ℕ) (d p : ℕ) [Fact p.Prime] (ιe : Fin d ≃ Letter ι) (E₀ z K₀ C₀ accuracy : ℝ)
    (e₁ : ℕ) (b₀ cGrid : ℝ) (u T C : ℝ) (i₀ : ℕ)
    (K : Type) [Field K] [NumberField K] [Algebra L K] [FiniteDimensional L K]
    (v₀ : Ideal (𝓞 L)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (point : ∀ v, ι → receiveField K p v₀ v)
    (τ : ℂ) (U₀ : Matrix ι ι ℂ) (v₁ : ι → ℂ)
    (hfield : (Module.finrank ℚ K:ℝ) + Q484.Division.rootDiscr K ≤ (M i₀:ℝ)^e₁)
    (fw : Q484.Local.complexBallApproximation K)
    (run : PhysicalDivisionAt seq L M D d p ιe E₀ z K₀ C₀ accuracy e₁ b₀ cGrid u T C i₀ K v₀ point τ U₀ v₁) :
    ProductDivisionAt seq L M D d p ιe E₀ z K₀ C₀ accuracy b₀ cGrid u T C i₀ K v₀ point τ U₀ v₁ := by
  unfold ProductDivisionAt
  intro k m N β R J₀ slots U G nz nb σ₀ ζ hζ hroot left bad hbad hleft hjoint hsize
    scale sz places Kv embed hZ I Ω limit W _ _ e shift a b P Q proj trim except deleted D₁ D₂
    H cost A B ε δ hD herr hp hq hbad' hH hlim hcost Y π₀ Z raw φ sample ha hb hz arch env hc
    perm raw' hproj base extra hsplit ℓ a₀ a₁ hl hs hn ha₀ ha₁ hrank hside node
  obtain ⟨original,eqn,hd,hu,hnorm,har,ht,hc',hcorrect,rp,rt⟩ :=
    productBeforeLift places Kv embed point e shift a b P Q proj trim except deleted ⌊scale*R^b₀⌋₊
      D₁ D₂ H scale cost limit A B ε δ hD herr hp hq hbad' ha hb hz arch env hc
  apply run σ₀ ζ hζ hroot left hbad hleft hjoint hsize hfield fw hZ perm raw'
    (fun u => (Z u).submatrix e e) (proj.submatrix e e) (trim.submatrix e e)
    (fun r w => (hproj r w).trans (eqn (r,w))) original deleted H cost hH hlim hcost hd hu
    hnorm har ht hc' hcorrect base extra hsplit ℓ a₀ a₁ hl hs hn ha₀ ha₁ _ hside node
  rw [rp,rt]
  exact hrank

#print axioms productDivision_of_physical
end Q484.QuantTheta
