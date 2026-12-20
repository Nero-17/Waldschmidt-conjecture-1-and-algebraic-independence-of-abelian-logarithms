import Q484.MixedSlots.ThreeGridNodeExcludeN6
import Q484.Crystal.ExceptionNeroFirstOverKernel
namespace Q484.Crystal.NeroFirstCopy
open Q484.CompareFull
open Q484.TraceNext Q484.OnePlaceFull
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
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
open Q484.OneEquation
open scoped Matrix
set_option linter.unusedVariables false
open Q484.Division Q484.Local
open Q484.Mixed
open Q484.ChartPhysical Q484.FourierCut Q484.Arch
def ThreeGridFirstExcludedN6 {I J F E : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [Field F] [NumberField F] [Algebra F ℂ]
    (L : IntermediateField F ℂ) [NumberField L] [Field E] {k₀ d : ℕ}
    (w : J → Fin (k₀+1) → I × Fin 4) (first : Fin (k₀+1)) (e : Coord I J ≃ Fin d)
    (A₀ : I × Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (weight : J × (Fin (k₀+1) → Fin 2) → L)
    (δ : ℂ) (Ω₀ : Label I J → Matrix (Fin 2) (Fin 2) ℂ)
    (M D : ℕ → ℕ) (e₁ : ℕ) (E₀ K₀ C₀ accuracy : ℝ)
    (tensor : (Fin (k₀+1) → Fin d) → MvPolynomial (Label I J × Fin 5) L)
    (b₀ cGrid u T A C : ℝ) (i₀ : ℕ)
    (S : AddSubgroup ((Fin (k₀+1) → Fin d) → ZMod (M i₀^(k₀+1))))
    (ι : L →+* E) (Γ : Label I J × Fin 5 → E)
    (v₀ : Ideal (𝓞 L)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(3 : ℤ)})] : Prop :=
    letI : Fact (Nat.Prime 3) := ⟨by decide⟩
    let k := k₀+1
    let origin := firstA w first (fun l => (A₀ l).map (algebraMap F L)) e weight
    let matrix := receivePolynomial e (receiveShears L)
    let tangent := receiveMatrix e δ (fun l => δ • (Ω₀ l)⁻¹)
    let m := M i₀
    let N := m ^ k
    let β := Fin ⌈X m^3⌉₊
    let R := smoothR m
    let J₀ := jetOrder m
    let slots := k*(⌈X m^3⌉₊*d)
    let G := Multiplicative (Fin d → ZMod N)
    ∀ [nz : NeZero N] [ne : Nonempty β] {K : Type}
    [Field K] [NumberField K] [Algebra L K] [FiniteDimensional L K]
    (σ₀ : K →ₐ[ℚ] ℂ)
    (hindex : S.index = m)
    (U V : Fin k → Matrix (Fin d) (Fin d) ℂ) (hDM : ∀ a, V a * U a = 1),
    let h₀ := fun i => algebraMap L K (origin i)
    ∀ (hsampled : sampledBounds (globalFullTransform U (fun j => σ₀ (h₀ j))) m k N S)
    (ζ : K) (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod N)) (hroot : ζ ^ N = 1)
    {B : ℝ} (hB : 1 ≤ B) (hB' : B ≤ (m:ℝ)^A)
    (hU : ∀ a i j, ‖U a i j‖ ≤ B) (hV : ∀ a i j, ‖V a i j‖ ≤ B)
    (left : Fin k × β → BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    {bad : ℕ} (hbad : (bad:ℝ) ≤ C*(R^30)⁻¹*Fintype.card (JetIndex d J₀ × G))
    (hleft : ∀ χ : G → G →* Kˣ, (∀ x y, (χ x y : K) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
      ∀ r w, ∃ L' E' : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (left r w).map σ₀.toRingHom = frequencyIdeal σ₀.toRingHom (fun _ => χ) divisionQ divisionQ_bijective (fun a => U a.1) J₀ r w + L' + E' ∧
      L'.rank ≤ bad ∧ ∀ i j, ‖E' i j‖ ≤ (2:ℝ)^(-((m:ℝ)*R^T)))
    (hjoint : jointEnvelope (K := K) (fun z => ∃ r w i j, left r w i j = z)
      ((m:ℝ)*R^u*Real.log 2))
    (hsize : ∀ r w (τ : K →+* ℂ) i j, ‖τ (left r w i j)‖ ≤ (2:ℝ)^((m:ℝ)*R^u)),
    let scale := (m:ℝ)*(D i₀:ℝ)^(2*exponent d k)
    let sz := ⌊scale*R^cGrid⌋₊+1
    let places := primesOverFinset v₀ (𝓞 K)
    let Kv := receiveField K 3 v₀
    let embed := fun v => algebraMap K (receiveField K 3 v₀ v)
    ∀ (hfield : (Module.finrank ℚ K:ℝ) + Q484.Division.rootDiscr K ≤ (M i₀:ℝ)^e₁)
    (fw : Q484.Local.complexBallApproximation K)
    (ρ : ∀ v, E →+* Kv v)
    (hcompat : ∀ v x, ρ v (ι x) = embed v (algebraMap L K x))
    (hZ : ∀ v r w a b, ‖embed v (left r w a b)‖ ≤ (2:ℝ)^((m:ℝ)*R^u)),
    let IX := JetIndex d J₀ × G
    let Ω := (Fin k × β) × BoundedFrequency d m
    let limit := scale*R^(b₀-1)
    let point := fun v x => ρ v (Γ x)
    ∀ (perm : Ideal (𝓞 K) → Equiv.Perm IX) (raw : Ω → Matrix IX IX (MvPolynomial (Label I J × Fin 5) K))
    (Z : Ω → Matrix IX IX K) (proj trim : Matrix IX IX K)
    (hproj : ∀ r w, left r w = Z (r,w) * proj)
    (original : ∀ v, Ω → Matrix IX IX (Kv v)) (deleted : ℕ) (H cost : ℝ)
    (hH : 0 ≤ H) (hlim : H ≤ limit) (hcost : cost ≤ limit)
    (hd : ∀ u i j, (raw u i j).totalDegree ≤ ⌊scale*R^b₀⌋₊)
    (hu : ∀ v u, ((Z u).map (embed v) - original v u).rank ≤ deleted)
    (hnorm : ∀ v u i j, ‖embed v ((Z u * proj) i j)‖ ≤ (2:ℝ)^H)
    (arch : ∀ u (σ : K →+* ℂ) i j d,
      ‖σ (((raw u * trim.map (MvPolynomial.C : K →+* MvPolynomial (Label I J × Fin 5) K) : Matrix IX IX (MvPolynomial (Label I J × Fin 5) K)) i j).coeff d)‖ ≤ (2:ℝ)^limit),
    let sample := fun (v : ↥places) u => ((waveShear (perm v.val) (raw u)).map
      (MvPolynomial.map (embed v))).map (MvPolynomial.eval (point v))
    let corrected : ↥places × Ω → Matrix IX IX (MvPolynomial (Label I J × Fin 5) K) := fun s =>
      waveShear (perm s.1.val) (raw s.2) * (waveShear (perm s.1.val) trim).map (MvPolynomial.C : K →+* MvPolynomial (Label I J × Fin 5) K)
    ∀ (ht : ∀ v u i j, ‖(original v u - sample v u) i j‖ ≤ (2:ℝ)^(-40 * scale))
    (hc : ∀ v u i j, ‖(sample v u * (waveShear (perm v.val) trim).map (embed v)) i j‖ ≤ (2:ℝ)^H)
    (hcorrect : jointEnvelope (K := K) (fun z => ∃ s i j d, (corrected s i j).coeff d = z) cost)
    (base extra : ℝ) (hsplit : K₀ = base + extra)
    (ℓ a₀ a₁ : ℕ) (hl : 0 < ℓ) (hs : 1 ≤ R)
    (hn : ℓ * ⌊R⌋₊^40 ≤ N) (ha : (2:ℝ)^30*a₀ ≤ base) (ha₁ : (2:ℝ)^30*a₁ ≤ extra)
    (hb : (deleted + (1-proj).rank + 2*(1-trim).rank)*⌊R⌋₊^31 ≤ a₁ * Fintype.card IX)
    (hside : (3 * (ℓ * ⌊R⌋₊^40) : ℕ) ≤ scale*R^C₀)

    (linear : Ideal (𝓞 K) → (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (hperm : ∀ v ∈ places, ∀ i, (perm v i).1 = i.1 ∧ (perm v i).2.toAdd = (linear v).val.mulVec i.2.toAdd)
    (hbudget : 2*d+2 ≤ a₀)
    (source : ∀ (i : (Label I J × Fin 5) → Fin sz) (φ : K →ₐ[L] ℂ),
      let x := fun a => ((i a).val : ℤ)
      let M := fun _ : Fin k =>
        (tangent * matrix.map (MvPolynomial.eval₂Hom (algebraMap L ℂ) (fun a => (x a : ℂ))))ᵀ
      let left : Fin k × β → BoundedFrequency d m → Matrix IX IX K := fun r w => (raw (r,w)).map (MvPolynomial.eval (fun a => (x a : K)))
      let I₀ := JetIndex d J₀ × (Fin d → Fin N)
      ∃ g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ,
    (∀ (r : Fin k × β) (u : BoundedFrequency d m),
      let basis := signedColumns (jetOrder m) (fun x : G => gridPoint (residuePoint (g.val.mulVec x.toAdd)))
        (symbolDirections (M r.1)) (frequency (N := m^k) (fun i : JetIndex d (jetOrder m) => i.val))
      ∃ (inv : Matrix I₀ IX ℂ) (err : Matrix IX IX ℂ) (B Z : Matrix I₀ I₀ ℂ),
      inv * basis = 1 ∧
      inv * ((left r u).map φ.toRingHom - err) * basis = B + Z ∧
      (∀ x y, frequencyBox ℓ ⌊smoothR m⌋₊ x ≠ frequencyBox ℓ ⌊smoothR m⌋₊ y → B x y = 0) ∧
      Z.rank * ⌊smoothR m⌋₊^31 ≤ (2*d+2) * Fintype.card IX ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ (2:ℝ)^(-(scale*(smoothR m)^(max (E₀+3) accuracy + 4))) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ 2^(scale*(smoothR m)^C₀))),
    ¬ NodeGrid L M D k d 3 e₁ E₀ K₀ C₀ accuracy (Label I J × Fin 5) origin tensor b₀ cGrid k u T A C i₀ matrix tangent S ι Γ v₀

theorem threeGridFirstExcludeN6 {I J F E : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [Field F] [NumberField F] [Algebra F ℂ]
    (L : IntermediateField F ℂ) [NumberField L] [Field E] {k₀ d : ℕ}
    (w : J → Fin (k₀+1) → I × Fin 4) (first : Fin (k₀+1)) (e : Coord I J ≃ Fin d)
    (A₀ : I × Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (weight : J × (Fin (k₀+1) → Fin 2) → L)
    (δ : ℂ) (Ω₀ : Label I J → Matrix (Fin 2) (Fin 2) ℂ)
    (M D : ℕ → ℕ) (e₁ : ℕ) (E₀ K₀ C₀ accuracy : ℝ)
    (tensor : (Fin (k₀+1) → Fin d) → MvPolynomial (Label I J × Fin 5) L)
    (b₀ cGrid u T A C : ℝ) (i₀ : ℕ)
    (S : AddSubgroup ((Fin (k₀+1) → Fin d) → ZMod (M i₀^(k₀+1))))
    (ι : L →+* E) (Γ : Label I J × Fin 5 → E)
    (v₀ : Ideal (𝓞 L)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(3 : ℤ)})] :
    ThreeGridFirstExcludedN6 L w first e A₀ weight δ Ω₀ M D e₁ E₀ K₀ C₀ accuracy tensor b₀ cGrid u T A C i₀ S ι Γ v₀ := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  unfold ThreeGridFirstExcludedN6
  intro k origin matrix tangent m N β R J₀ slots G nz ne K _ _ _ _ σ₀
  exact threeGridNodeExcludeN6 L M D (k₀+1) d 3 e₁ E₀ K₀ C₀ accuracy (Label I J × Fin 5)
    (firstA w first (fun l => (A₀ l).map (algebraMap F L)) e weight) tensor b₀ cGrid (k₀+1) u T A C i₀
    (receivePolynomial e (receiveShears L)) (receiveMatrix e δ (fun l => δ • (Ω₀ l)⁻¹)) S ι Γ v₀ σ₀
#print axioms threeGridFirstExcludeN6
end Q484.Crystal.NeroFirstCopy


