import Q484.QuantFull.GeometricLetters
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
variable {I₁ T₂ L₀ : Type} [Fintype I₁] [Fintype T₂] [DecidableEq I₁] [DecidableEq T₂] [Nonempty (I₁ ⊕ T₂)]
    [NormedField L₀] [CharZero L₀] [IsUltrametricDist L₀] {r t : ℕ} {E : ℝ} {x₀ : (I₁ ⊕ T₂) → L₀}

open Q484.OneEquation Q484.ChartPhysical Q484.FourierCut Q484.Arch
set_option linter.unusedVariables false
open Q484.Readout
def AlignedLetters (stable : Prop) (seq : QuantitativeInput r t E x₀) (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
    (M : ℕ → ℕ) (D : ℕ → ℕ) (d p : ℕ) [Fact p.Prime] (ιe : Fin d ≃ Letter (I₁ ⊕ T₂)) (E₀ z K₀ C₀ accuracy : ℝ)
    (b₀ cGrid : ℝ) (u T C : ℝ) (i₀ : ℕ)
    (K : Type) [Field K] [NumberField K] [Algebra L K] [FiniteDimensional L K]
    (v₀ : Ideal (𝓞 L)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (point : ∀ v, (I₁ ⊕ T₂) → receiveField K p v₀ v)
    (τ : ℂ) (U₀ : Matrix (I₁ ⊕ T₂) (I₁ ⊕ T₂) ℂ) (v₁ : (I₁ ⊕ T₂) → ℂ)
    [IsScalarTower ℚ L K]
    (g : (K ≃ₐ[L] K) → (Matrix (Fin d) (Fin d) (ZMod (M i₀^(Fintype.card (I₁ ⊕ T₂)*r))))ˣ) (σ₀ : K →ₐ[ℚ] ℂ) (ζ : K)
    {V : Type} [AddCommGroup V] [DistribMulAction (K ≃ₐ[L] K) V]
    (label : (I₁ ⊕ T₂ → ZMod (M i₀^(Fintype.card (I₁ ⊕ T₂)*r))) →+ V)
    (hi : Function.Injective label)
    (ho : ∀ y, M i₀^(Fintype.card (I₁ ⊕ T₂)*r) • y = 0 → ∃ x, label x = y)
    (Q : V) (hf : ∀ gal₀ : K ≃ₐ[L] K, gal₀ • (M i₀^(Fintype.card (I₁ ⊕ T₂)*r) • Q) =
       M i₀^(Fintype.card (I₁ ⊕ T₂)*r) • Q) : Prop :=
    let k := Fintype.card (I₁ ⊕ T₂) * r
    let m := M i₀
    let N := m ^ k
    let β := Fin ⌈X m^3⌉₊
    let R := smoothR m
    let J₀ := jetOrder m
    let slots := k*(⌈X m^3⌉₊*d)
    let U := fun _ : Fin k => ((periodDiagonal τ U₀ * jetMatrix v₁).submatrix ιe ιe)ᵀ
    let G := Multiplicative (Fin d → ZMod N)
    ∀ target : Prop, (∀ [NeZero N] [Nonempty β]
    (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod N)) (hroot : ζ ^ N = 1)
    (first : BoundedFrequency d m → FullGrid (I₁ ⊕ T₂) N → (Fin d → ℕ) → K)
    (y₁ : FullGrid (I₁ ⊕ T₂) N → T₂ → Kˣ)
    (chi : BoundedFrequency d m → T₂ → ℤ)
    (wt : BoundedFrequency d m → Fin d → ℤ),
    let W := FullGrid (I₁ ⊕ T₂) N
    let rows := fun u y => Q484.Mixed.jetConvolution (first u y)
      (torusJet (y₁ y) (chi u) (fun i => (wt u i : K)))
    let Y₀ := JetIndex d J₀ × W
    let ix := Equiv.prodCongr (Equiv.refl (JetIndex d J₀)) (mixedOrder ιe N)
    let Z₀ := fun u => productJet J₀ (rows u)
    ∀ (proj : Matrix Y₀ Y₀ K)
    (bad : BoundedFrequency d m → Finset (FullGrid (I₁ ⊕ T₂) N))
    (deleted : ℕ) (hbad : ((deleted+(1-proj).rank:ℕ):ℝ) ≤ C*(R^30)⁻¹*Fintype.card Y₀)
    (hcount : ∀ w, Fintype.card (JetIndex d J₀) * (bad w).card ≤ deleted)
    (hrow : ∀ w, ∀ y ∉ bad w, ∀ j, (∑ i, j i) < J₀ →
      ‖σ₀ (rows w y j) - mixedMode ιe ((periodDiagonal τ U₀ * jetMatrix v₁).submatrix ιe ιe)ᵀ w y j‖ ≤
        (2:ℝ)^(-((m:ℝ)*R^T)))
    (hjoint : jointEnvelope (K := K) (fun z => ∃ w i j, (Z₀ w * proj) i j = z)
      ((m:ℝ)*R^(u-1)*Real.log 2))
    (hsize : ∀ w (τ : K →+* ℂ) i j, ‖τ ((Z₀ w * proj) i j)‖ ≤ (2:ℝ)^((m:ℝ)*R^(u-1))),
    let scale := (m:ℝ)*(D i₀:ℝ)^((1+seq.θ)*exponent d k)
    let sz := ⌊scale*R^cGrid⌋₊+1
    let places := primesOverFinset v₀ (𝓞 K)
    let Kv := receiveField K p v₀
    let embed := fun v => algebraMap K (receiveField K p v₀ v)
    ∀ (hZ : ∀ v w a b, ‖embed v ((Z₀ w * proj) a b)‖ ≤ (2:ℝ)^((m:ℝ)*R^u)),
    let I := JetIndex d J₀ × G
    let Ω := (Fin k × β) × BoundedFrequency d m
    let limit := scale*R^(b₀-1)
    ∀ (ℓ a a₁ : ℕ) (hl : 0 < ℓ) (hs : 1 ≤ R)
    (hn : ℓ * ⌊R⌋₊ ^ 40 ≤ N)
    (hrank : (1-proj).rank * ⌊R⌋₊^31 ≤ a₁ * Fintype.card Y₀)
    (hK : K₀ = (2:ℝ)^30*a + 2^30*a₁),
    let Rₛ := ⌊R⌋₊
    let Pₛ := scale
    let Iₛ := JetIndex d J₀ × (Fin d → Fin N)
    (3 * (ℓ * Rₛ ^ 40) : ℕ) ≤ Pₛ*(R)^C₀ →
    ℓ ≤ m^2 → 2*d+2 ≤ a →
    (∀ gal₀ : K ≃ₐ[L] K, gal₀ ≠ 1 → ∀ w,
      RawOrbit ιe label hi ho Q hf J₀ m ℓ Rₛ gal₀ (orbitEmbedding σ₀ gal₀).toRingHom
        ((periodDiagonal τ U₀ * jetMatrix v₁).submatrix ιe ιe)ᵀ (rows w)
        ((2:ℝ)^(-(Pₛ*R^(2:ℝ)))) (2^(Pₛ*R^C₀))) →
    (stable → ∀ goal : Prop,
    let e₀ := mixedOrder ιe N
    let a := fun u : Ω => first u.2
    let χ := fun u : Ω => chi u.2
    let weights := fun u : Ω => wt u.2
    let y₀ := y₁
    (∀ (shift : Ideal (𝓞 K) → Equiv.Perm W)
    (P : Ω → W → (Fin d → ℕ) → MvPolynomial (I₁ ⊕ T₂) K)
    (cut : ℕ) (hN : ¬p ∣ N)
    (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hrad : r^(p-1) ≤ (p:ℝ)⁻¹)
    (hu : ∀ v i, ‖point v (.inr i)‖ ≤ r/2) (row : W → ℕ)
    (ζ : W → T₂ → Kˣ) (hζ : ∀ y i, (ζ y i : K)^N = 1)
    (hy : ∀ v y i, embed v (y₀ y i : K) =
      NormedSpace.exp (((row (shift v.val y) : Kv v) / N) * point v (.inr i)) * embed v (ζ (shift v.val y) i : K))
    (χ : Ω → T₂ → ℤ) (t₀ : Fin d) (weights : Ω → Fin d → ℤ)
    (trim : Matrix (JetIndex d J₀ × W) (JetIndex d J₀ × W) K)
    (except : ↥places → Ω → Finset W) (deleted D₁ : ℕ)
    (H cost A B ε H₁ H₃ A₁ : ℝ) (hBr : 1 ≤ B*r) (hweights : ∀ u i, |(weights u i : ℝ)| ≤ A₁)
    (hc : J₀ ≤ cut) (hB : 1 ≤ B) (hrw : ∀ y, row y ≤ N) (hχ : ∀ u, (∑ i, |(χ u i : ℝ)|) ≤ A₁)
    (hD : D₁+(cut+J₀*1) ≤ ⌊scale*R^b₀⌋₊) (herr : max (ε*B^J₀) (A*((1/2:ℝ)^(cut+1)*B^J₀)) ≤ (2:ℝ)^(-40*scale))
    (hp : ∀ u y j, (∑ i, j i) ≤ J₀ → (P u y j).totalDegree ≤ D₁)
    (hbad : ∀ v u, Fintype.card (JetIndex d J₀) * (except v u).card ≤ deleted)
    (hH : 0 ≤ H) (hlim : H ≤ limit) (hcost : cost ≤ limit),
    let w := fun u (_ : W) i => (weights u i : K)
    let W₁ := fun u (y : W) => markedWeight I₁ (χ u) t₀ (w u y)
    let b := fun u y => torusJet (y₀ y) (χ u) (w u y)
    let Q := fun u y j => correctedTorusJet I₁ (row y) N (ζ y) (χ u) t₀ (W₁ u y) cut j
    let Y := JetIndex d J₀ × W
    let π₀ := fun v => productPerm d J₀ (shift v)
    let Z := fun u => productJet J₀ (fun y => Q484.Mixed.jetConvolution (a u y) (b u y))
    let raw := fun u => productJet J₀ (fun y => Q484.Mixed.jetConvolution (P u y) (Q u y))
    let φ := fun v => (MvPolynomial.eval (point v)).comp (MvPolynomial.map (embed v))
    let sample := fun (v : ↥places) u => ((waveShear (π₀ v.val) (raw u)).map
      (MvPolynomial.map (embed v))).map (MvPolynomial.eval (point v))
    (∀ v u y, y ∉ except v u → ∀ j, (∑ i, j i) ≤ J₀ →
      ‖embed v (a u y j) - φ v (P u (shift v.val y) j)‖ ≤ ε ∧
      ‖φ v (P u (shift v.val y) j)‖ ≤ A) →
    (∀ v u i j, ‖embed v ((Z u * proj) i j)‖ ≤ (2:ℝ)^H) →
    (∀ u (σ : K →+* ℂ) i j d,
      ‖σ (((raw u * trim.map (MvPolynomial.C : K →+* MvPolynomial (I₁ ⊕ T₂) K) : Matrix Y Y (MvPolynomial (I₁ ⊕ T₂) K)) i j).coeff d)‖ ≤ (2:ℝ)^limit) →
    (jointEnvelope (K := K) (fun z => ∃ u i j d,
      ((raw u * trim.map (MvPolynomial.C : K →+* MvPolynomial (I₁ ⊕ T₂) K) : Matrix Y Y (MvPolynomial (I₁ ⊕ T₂) K)) i j).coeff d = z) cost ∨
    (jointEnvelope (K := K) (fun z => ∃ u y j, (∑ i, j i) ≤ J₀ ∧ ∃ m, (P u y j).coeff m = z) H₁ ∧
    jointEnvelope (K := K) (fun z => ∃ i j, trim i j = z) H₃ ∧
    H₁ + ((Real.log ((N ^ cut * cut.factorial : ℕ) : ℝ) + cut * Real.log (max 1 A₁)) +
        (Real.log (J₀.factorial : ℝ) + J₀ * Real.log (max 1 A₁)) +
        Real.log (((Fintype.card (Fin (cut+1)) : ℝ) + 1) *
          ((cut : ℝ) + 1) ^ Fintype.card (I₁ ⊕ T₂)) +
        (J₀ * (Real.log (max 1 A₁) + Real.log (2 * ((1 : ℝ) + 1) ^ Fintype.card (I₁ ⊕ T₂))) + Real.log (J₀.factorial : ℝ)) +
        Real.log (((Fintype.card (JetIndex d (J₀+1)) : ℝ) + 1) *
          ((cut : ℝ) + 1) ^ Fintype.card (I₁ ⊕ T₂))) + Real.log (((Fintype.card (JetIndex d (J₀+1)) : ℝ) + 1) *
      ((D₁ : ℝ) + 1) ^ Fintype.card (I₁ ⊕ T₂)) + H₃ + Real.log ((Fintype.card Y : ℝ) + 1) ≤ cost)) →
    (∀ v u i j, ‖(sample v u * (waveShear (π₀ v.val) trim).map (embed v)) i j‖ ≤ (2:ℝ)^H) →
    let e := Equiv.prodCongr (Equiv.refl (JetIndex d J₀)) e₀
    let perm := fun v => (e.trans (π₀ v)).trans e.symm
    let raw' := fun u => (raw u).submatrix e e
    ∀ (hb : (deleted + (1-proj).rank + 2*(1-trim).rank)*⌊R⌋₊^31 ≤ a₁ * Fintype.card Y₀)
    (node : ∀ v ∈ places, ∀ (i : (I₁ ⊕ T₂) → Fin sz) (φ : K →ₐ[L] ℂ),
      let x := fun a => ((i a).val : ℤ)
      let M := fun _ : Fin k =>
        ((periodDiagonal τ U₀ * jetMatrix (fun a => (x a : ℂ))).submatrix ιe ιe)ᵀ
      let left : Fin k × β → BoundedFrequency d m → Matrix I I K := fun r w => (waveShear (perm v) (raw' (r,w))).map (MvPolynomial.eval (fun a => (x a : K)))
      let I₀ := JetIndex d J₀ × (Fin d → Fin N)
      ∃ g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ,
    (∀ (r : Fin k × β) (u : BoundedFrequency d m),
      AnalyticRow J₀ m ℓ ⌊R⌋₊ φ.toRingHom (fun a => (x a : K)) g (M r.1) e₀ (shift v)
        (P (r,u)) row ζ (χ (r,u)) t₀ (w (r,u) (e₀ 1)) cut
        ((2:ℝ)^(-(scale*R^(max (E₀+3) accuracy + 4)))) (2^(scale*R^C₀)))), goal) → goal) → target) → target



theorem alignedLetters (stable : Prop) (seq : QuantitativeInput r t E x₀) (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
    (M : ℕ → ℕ) (D : ℕ → ℕ) (d p : ℕ) [Fact p.Prime] (ιe : Fin d ≃ Letter (I₁ ⊕ T₂)) (E₀ z K₀ C₀ accuracy : ℝ)
    (b₀ cGrid : ℝ) (u T C : ℝ) (i₀ : ℕ)
    (K : Type) [Field K] [NumberField K] [Algebra L K] [FiniteDimensional L K]
    (v₀ : Ideal (𝓞 L)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (point : ∀ v, (I₁ ⊕ T₂) → receiveField K p v₀ v)
    (τ : ℂ) (U₀ : Matrix (I₁ ⊕ T₂) (I₁ ⊕ T₂) ℂ) (v₁ : (I₁ ⊕ T₂) → ℂ)
    [IsScalarTower ℚ L K]
    (g : (K ≃ₐ[L] K) → (Matrix (Fin d) (Fin d) (ZMod (M i₀^(Fintype.card (I₁ ⊕ T₂)*r))))ˣ) (σ₀ : K →ₐ[ℚ] ℂ) (ζ : K)
    {V : Type} [AddCommGroup V] [DistribMulAction (K ≃ₐ[L] K) V]
    (label : (I₁ ⊕ T₂ → ZMod (M i₀^(Fintype.card (I₁ ⊕ T₂)*r))) →+ V)
    (hi : Function.Injective label)
    (ho : ∀ y, M i₀^(Fintype.card (I₁ ⊕ T₂)*r) • y = 0 → ∃ x, label x = y)
    (Q : V) (hf : ∀ gal₀ : K ≃ₐ[L] K, gal₀ • (M i₀^(Fintype.card (I₁ ⊕ T₂)*r) • Q) =
       M i₀^(Fintype.card (I₁ ⊕ T₂)*r) • Q)
    [NeZero (M i₀^(Fintype.card (I₁ ⊕ T₂)*r))]
    (data : AlignedLetters stable seq L M D d p ιe E₀ z K₀ C₀ accuracy b₀ cGrid u T C i₀ K v₀ point τ U₀ v₁ g σ₀ ζ label hi ho Q hf) :
    GeometricLetters stable seq L M D d p ιe E₀ z K₀ C₀ accuracy b₀ cGrid u T C i₀ K v₀ point τ U₀ v₁ g σ₀ ζ label hi ho Q hf := by
  unfold AlignedLetters at data
  unfold GeometricLetters
  intro k m N β R J₀ slots U G target build
  refine data target ?_
  intro nz nb hζ hroot first y₁ chi wt W rows Y₀ ix Z₀ proj bad deleted hbad hcount hrow hjoint hsize
    scale sz places Kv embed hZ I Ω limit ℓ a a₁ hl hs hn hrank hK Rₛ Pₛ Iₛ hside hm hd boxes recv
  have card : Fintype.card I = Fintype.card Y₀ := Fintype.card_congr ix
  have rank : (1-proj.submatrix ix ix).rank = (1-proj).rank := by
    have eq : 1 - proj.submatrix ix ix = (1-proj).submatrix ix ix := by
      apply Matrix.ext
      intro i j
      simp [Matrix.one_apply]
    rw [eq, Matrix.rank_submatrix]
  have mul (w : BoundedFrequency d m) : (Z₀ w).submatrix ix ix * proj.submatrix ix ix =
      (Z₀ w * proj).submatrix ix ix := by rw [Matrix.submatrix_mul_equiv]
  refine build hζ hroot rows (proj.submatrix ix ix) bad deleted ?_ hcount hrow ?_ ?_ ?_
    ℓ a a₁ hl hs hn ?_ hK hside hm hd boxes ?_
  · rw [rank]
    change _ ≤ _ * (Fintype.card I : ℝ)
    rw [card]
    exact hbad
  · apply hjoint.mono _ le_rfl
    rintro x ⟨r,w,i,j,hx⟩
    exact ⟨w,ix i,ix j,(congrArg (fun B => B i j) (mul w).symm).trans hx⟩
  · intro r w ψ i j
    change ‖ψ (((Z₀ w).submatrix ix ix * proj.submatrix ix ix) i j)‖ ≤ _
    rw [mul]
    exact hsize w ψ (ix i) (ix j)
  · intro v r w i j
    change ‖embed v (((Z₀ w).submatrix ix ix * proj.submatrix ix ix) i j)‖ ≤ _
    rw [mul]
    exact hZ v w (ix i) (ix j)
  · rw [rank,card]
    exact hrank
  intro hstable goal finish
  refine recv hstable goal ?_
  intro shift P cut hN rad hr hr1 hrad hu row roots hroots hy t₀ trim except deleted₁ D₁
    H cost A B ε H₁ H₃ A₁ hBr hw hc hB hrw hχ hD herr hp hbad₁ hH hlim hcost
  intro w W₁ b Q₁ Y π₀ Z raw φ sample ha hz arch env ht e perm raw' hb node
  exact finish W (mixedOrder ιe N) shift (fun u => first u.2) P cut hN rad hr hr1 hrad hu row
    roots y₁ hroots hy (fun u => chi u.2) t₀ (fun u => wt u.2) proj trim except deleted₁ D₁
    H cost A B ε H₁ H₃ A₁ hBr hw hc hB hrw hχ hD herr hp hbad₁ hH hlim hcost
    ha hz arch env ht (fun _ w => mul w) ((2:ℝ)^30*a) (2^30*a₁) hK
    ℓ a a₁ hl hs hn le_rfl le_rfl (by rw [card]; exact hb) hside hm hd node

#print axioms alignedLetters
end Q484.QuantTheta
