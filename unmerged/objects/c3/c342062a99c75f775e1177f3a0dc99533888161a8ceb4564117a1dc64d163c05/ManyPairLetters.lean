import Q484.JointCrystal.ManyPairBoxTargets
import Q484.SingleCrystal.WindowLetters
import Q484.SingleCrystal.ChainWideInstalled
import Q484.SingleCrystal.ChainInstalled
namespace Q484.JointCrystal
open Q484.PositiveSection
open Q484.Quant Q484.Spectral Q484.MovingCompare Q484.Corners
open Q484.Upper Q484.Height Q484.Crystal Q484.General
open Q484.Main (sampledIndex integralSolutions)
open Q484.Readout Q484.Smooth Q484.Scales Q484.Compression Q484.Stopping Q484.Tensor Filter
open scoped Classical
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 400000
set_option Elab.async false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false



def ManyPairWindowLetters {I : Type} [Fintype I]
    [DecidableEq I] {d n : ℕ}
    (h : Fin d ≃ Q484.CrystalFull.Letter I)
    (u : Q484.CrystalFull.Frame ℂ) (v₀ : I → Q484.CrystalFull.Frame ℂ)
    
    {K K₀ : Type} [Field K₀] [NumberField K₀] [Field K] [NumberField K] [Algebra K₀ K]
    [IsScalarTower ℚ K₀ K] [FiniteDimensional K₀ K] [IsGalois K₀ K] [Fintype (K ≃ₐ[K₀] K)]
    (a C : ℝ) (d₀ exponent cc m D : ℕ) [NeZero (m^(2*n))] [Nonempty (Fin ⌈X m^3⌉₊)]
    (S₀ : AddSubgroup ((Fin (2*n) → Q484.CrystalFull.Letter I) → ZMod (m^(2*n))))
    (σ : (K ≃ₐ[K₀] K) →* CoordinateAut (Fin (2*n) → Q484.CrystalFull.Letter I) (m^(2*n)))
    (event : (K ≃ₐ[K₀] K) → Prop) : Prop :=
      let N := m^(2*n)
      let R := smoothR m
      let β := Fin ⌈X m^3⌉₊
      let J := jetOrder m
      let J₀ := m*⌈R⌉₊^((2*n)+65)
      let side := ⌊(m:ℝ)*(D:ℝ)^(2*a)*R^C⌋₊
      let Wmax := (2:ℝ)^((m:ℝ)*R^((d₀+10:ℕ):ℝ))
      let tol := (2:ℝ)^(-3*precision a m D)
      let M := fun _ : Fin (2*n) => manyBoxBasis h u v₀
      let direction := pureCoordinates (2*n) (manyDirection I ℂ ∘ h)
      let k₃ := (2*n)*(⌈X m^3⌉₊*d)
      let m₁ := d^(2*n)*⌈X m^3⌉₊^(2*n)
      let s := gridS (2*n) m
      ∀ Result : Prop, (∀         (P₀ : (↥(allSelections (Fin (2*n)) (β × Fin d)) → ZMod N) → Prop)
        [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)],
      let G := Multiplicative (Fin d → ZMod N)
      let full := collapsedFull (↥((fullSelectionIndices (Fin (2*n)) (β × Fin d))ᶜ)) (Fin (2*n) → β)
      let X₀ := Subtype P₀ × ((RetainedBox full m J × (Fin (2*n) × β → G)) × (Fin (2*n) × β → JetIndex d J₀))
      let Ξ := (Fin (m₁*s) × Bool) × ((Fin (2*n) → ℤ) ⊕ Finset (Fin (2*n)))
      let P₁ := ↥((fullSelectionIndices (Fin (2*n)) (β × Fin d))ᶜ)
      let W₀ := (P₁ → ZMod N) × (Fin (2*n) × β → JetIndex d J₀)
      let T := Fin (m₁*s) × Bool
      let budget := (m:ℝ)*R^((exponent+135:ℕ):ℝ)
      let δ := (1/2:ℝ)^(⌈precision 0 m D * R ^ ((windowPhysicalDegree d₀+1:ℕ):ℝ)⌉₊/8)
      ∀ [Fintype S₀] (τ : K →ₐ[ℚ] ℂ) (ii : K₀)
        (hii : τ (algebraMap K₀ K ii) = Complex.I)
        {H : ℕ} (idx : ((Fin k₃ → Fin N) × (W₀ × JetIndex (fullᶜ).card J)) ≃ Fin H)
        {W₂ κ : Type} [Fintype W₂] [DecidableEq W₂] [Fintype κ] [DecidableEq κ]
        (col : ((Fin (2*n) → Fin N) × (W₂ × JetIndex (fullᶜ).card J)) ≃ Fin H)
        (hH : 0 < H) (hsize : H*N^m₁ ≤ 2^(auxU (2*n) m/2)) (hX : Fintype.card X₀ = H*N^m₁)
        (hs₀ : 0 < m₁*s)
        {b₀ : ℕ} [Nonempty (sliceData H m₁ N s)] (hb₀ : 0 < b₀) (data : Fin b₀ ≃ sliceData H m₁ N s)
        (row : X₀ ≃ Fin H × (↥full → Fin m × Multiplicative S₀))
        (key : Fin m₁ ↪ (Fin (2*n) → κ))
        (coord : Fin m₁ ≃ ↥full × (Fin (2*n) → Q484.CrystalFull.Letter I))
        (rest : T → W₂ → (Fin (2*n) → κ) → (↥full → Multiplicative S₀) → ℂ × ((P₁ ⊕ (Fin (2*n) → β)) → ℂ))
        (b' : T → W₂ → Fin (2*n) → κ → ℂ)
        (U V : T → Matrix (Fin H) (Fin H) ℂ) (huv : ∀ t, U t * V t = 1) (hvu : ∀ t, V t * U t = 1)
        {S : Type} {k₂ : ℕ}
        (letter : Ξ → (Fin k₂ → ℤ) ⊕ Finset (Fin k₂)) (sign : Ξ → ℤ)
        (raw : S → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
        (shift : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
        (pick : Ξ × (Fin (2*n) × β) → S)
        (coef : ↥(allSelections (Fin (2*n)) (β × Fin d)) → P₁ ⊕ (Fin (2*n) → β) → K)
        (χ : Fin (2*n) × β → G → G →* Kˣ) (ζ : K) (Q : Fin (2*n) × β → G → Fin d → ZMod N),
      let Z := letterBlocks (G := G) P₀ full m J J₀ letter sign (fun p => raw (pick p)) coef χ ζ Q
      let v := fun (r : ↥full) (g : Multiplicative S₀) (p : Fin m₁) =>
        if (coord p).1 = r then g.toAdd.val (coord p).2 else 0
      let H₀ := fun (r : ↥full) (p : Fin m₁) =>
        if (coord p).1 = r then Q484.CrystalFull.pairColumn n u v₀ (coord p).2 else 0
      let e₁ := passiveEquiv (spectatorEquiv (orbitEquiv full m J (Multiplicative S₀)) W₂) col
      let lhs := fun t => passiveTransport row e₁ (U t)
      let rhs := fun t => passiveTransport e₁ row (V t)
      let phase := fun t : T => coordinatePhase (gridCoefficient full key v H₀ (rest t)) (b' t) (key (gridActive t))
      let principal := fun t l => lhs t * selectionAlphabet N Finset.univ (phase t)
        (spectatorAction W₂ (labelAction full m J)) l * rhs t
      (∀ l mask, letter l = Sum.inr mask → sign l = 1 ∨ sign l = -1) →
      (∀ i j, ((1 : ℕ) : K) * coef i j ∈ (integralClosure ℤ K).toSubring) →
      (∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (coef i j)‖ ≤ 1) →
      (∀ p, Function.Injective (χ p)) → ζ ^ N = 1 →
      ((1-shift).rank:ℝ)*R^31 ≤ Fintype.card (JetIndex d J₀ × G) * (2*(cc:ℝ)) →
      let shifted := fun t : Option S => Option.elim t 1 raw * shift
      Q484.Local.jointEnvelope (fun z => ∃ t i j, shifted t i j = z)
        ((m:ℝ)*R^(exponent+101)*Real.log 2) →
      (∀ (ψ : K →+* ℂ) t i j, ‖ψ (shifted t i j)‖ ≤ (2:ℝ)^((m:ℝ)*R^(exponent+101))) →
      Q484.PositiveSection.physicalOutput X₀ T (2*n) K m (windowPhysicalDegree d₀) R δ τ.toRingHom (fun t l => Z (t,l)) principal →
      (∀ g, event g →
        let Sg := S₀.map (σ g).toAddEquiv.toAddMonoidHom
        BoxStageInput (k := k₃) (m := m) (J := J) (J₀ := J₀) (G := G)
          (Equiv.arrowCongr (Equiv.refl (Fin (2*n))) h) Sg P₀ (orbitEmbedding τ g).toRingHom
          M direction side ⌈R⌉₊ tol Z Wmax) →
      Result) → Result

end Q484.JointCrystal
