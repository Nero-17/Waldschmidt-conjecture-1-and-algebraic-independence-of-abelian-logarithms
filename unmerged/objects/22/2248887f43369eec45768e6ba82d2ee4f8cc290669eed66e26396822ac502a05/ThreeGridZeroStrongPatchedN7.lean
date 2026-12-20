import Q484.MixedSlots.ThreeGridZeroPatchN7
import Q484.MixedSlots.ThreeGridZeroDReadStrongN7
import Q484.MixedSlots.ThreeGridZeroTrimN7
import Q484.MixedSlots.ThreeGridZeroTrimLocalN7
namespace Q484.Crystal.NeroFirstCopy
open Q484.MixedSlots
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

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2100000
open Q484.PositiveSection
open Q484.OneEquation
open scoped Matrix
set_option linter.unusedVariables false
open Q484.Division Q484.Local
open Q484.Mixed
open Q484.ChartPhysical Q484.FourierCut Q484.Arch
open MvPolynomial
open Q484.Height Q484.JointCrystal Q484.Crystal WeierstrassCurve.Affine
open scoped PeriodPair
def ThreeGridZeroStrongPatchedN7 {I J F E : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [Field F] [NumberField F] [Algebra F ℂ]
    (L : IntermediateField F ℂ) [NumberField L] [Field E] {k₀ d : ℕ}
    (w : J → Fin (k₀+1) → I × Fin 4) (first : Fin (k₀+1)) (e : Coord I J ≃ Fin d)
    (A₀ : I × Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (weight : J × (Fin (k₀+1) → Fin 2) → L)
    (Ω₀ : Label I J → Matrix (Fin 2) (Fin 2) ℂ)
    (M D : ℕ → ℕ) (e₁ : ℕ) (E₀ K₀ C₀ accuracy : ℝ)
    (tensor : (Fin (k₀+1) → Fin d) → MvPolynomial (Label I J × Fin 5) L)
    (b₀ cGrid u T A C : ℝ) (i₀ : ℕ)
    (S : AddSubgroup ((Fin (k₀+1) → Fin d) → ZMod (M i₀^(k₀+1))))
    (ι : L →+* E) (Γ : Label I J × Fin 5 → E)
    (v₀ : Ideal (𝓞 L)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(3 : ℤ)})] : Prop :=
    letI : Fact (Nat.Prime 3) := ⟨by decide⟩
    let δ := 2 * Real.pi * Complex.I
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

    (ℓ H₁ bits : ℕ),
    let scale := (m:ℝ)*(D i₀:ℝ)^(2*exponent d k)
    let sz := ⌊scale*R^cGrid⌋₊+1
    let Ω := (Fin k × β) × BoundedFrequency d m
    ∀ (rep : (K ≃ₐ[L] K) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (σ : K →ₐ[L] ℂ) (pp : (Label I J) → PeriodPair) (coords : (Fin d → Fin N) → (Label I J) × Fin 3 → ℂ)
    (regular : (Fin d → Fin N) → Prop),
    let z := fun i => threeGridDReadN7 e δ tangent i 0
    let wdir := fun i => threeGridDReadN7 e δ tangent i 1
    let r₁ := fun i j => matrix (threeGridDSlotN7 e i 0) j
    let r₂ := fun i j => matrix (threeGridDSlotN7 e i 1) j
    ∀
    (base : threeGridZeroPhysicalRegularReadN7 (Vars := (Label I J × Fin 5)) (J := J₀) (m := m) (L := ℓ)
      (H := H₁) (bits := bits) (R := ⌊R⌋₊) (Equiv.refl G) (Equiv.refl G) rep σ pp coords regular z wdir)

    (hl : 0 < ℓ) (hr : 0 < ⌊R⌋₊) (hn : ℓ * ⌊R⌋₊ ^ 40 ≤ N) (hm : ℓ ≤ m^2)
    (g₂ : (Label I J) → L)
    (q : Ω → MvPolynomial ((Label I J × Fin 5) ⊕ ((Label I J) × Fin 3)) L)
    (hg₂ : ∀ i, algebraMap L ℂ (g₂ i) = (pp i).g₂ / 2)
    (cut : Finset G) (ht : cut.card * ⌊R⌋₊^40 ≤ Fintype.card G)
    {region : Set (Fin d → ℝ)} {η : ℝ}
    {deg bits₀ : ℕ} {ρ margin radius dirCost : ℝ}
    (hw : 1 ≤ radius) (hz : generatorBalls (threeGridManyVectorN6 pp z wdir) region η ρ radius)
    (hη : 0 < η) (hρ : 0 < ρ) (hδ : 0 < margin)
    (hu : ∀ x ∈ region, ∀ i, margin ≤ x i ∧ x i ≤ 1 - margin)
    (ha : 1 ≤ dirCost) (hcut : 8 * ((bits : ℝ) / ρ + 2 * bits / η) ≤ ℓ)
    (cost : (2 : ℝ) ^ H₁ * (dirCost * (2 * ℓ)) ^ J₀ * (4 * (ℓ : ℝ) + 1) ^ d ≤ 2 ^ bits₀)
    (hB : bits₀ ≤ bits) (hd : J₀ + d < bits) (hK : 2 * Real.pi ≤ dirCost)
    (hm₃ : 3 ≤ m) (hJ : J₀ ≤ m^2)
    (hbits : Real.logb 2 (m:ℝ) * ((2*d+k*d : ℕ):ℝ) + scale*(Q484.Scales.smoothR m)^(max (E₀+3) accuracy + 4) ≤ bits)
    (hmain : Real.logb 2 (m:ℝ)*((3*d : ℕ):ℝ) + H₁ ≤ scale*(Q484.Scales.smoothR m)^C₀)
    (htube : ∀ x ∉ cut, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint x.toAdd)) regionᶜ)
    (data : ∀ (i : (Label I J × Fin 5) → Fin sz),
      let x := fun a => ((i a).val : ℤ)
      let ev := eval₂Hom (algebraMap L ℂ) (fun a => (x a : ℂ))
      let M := (tangent * matrix.map ev)ᵀ
      (∀ i, (∑ j, ‖symbolDirections M i j‖) * (2 * Real.pi) ≤ dirCost) ∧
      ∀ t (φ : K →ₐ[L] ℂ), let p := threeGridManySpecializeN6 K x (q t); p.totalDegree ≤ deg ∧ (∑ j ∈ p.support, ‖φ (p.coeff j)‖) * radius ^ deg ≤ (2 : ℝ) ^ H₁),
    ∃ values : G → (Label I J) × Fin 3 → K,
    ∃ c : (Fin d → Fin N) → (Label I J) × Fin 3 → ℂ,
    (∀ x, regular x → c x = coords x) ∧
    (∀ x, ¬ regular x → c x = 0) ∧
    (∀ φ : K →ₐ[L] ℂ, ∀ γ : K ≃ₐ[L] K, (∀ z, σ (γ z) = φ z) →
      ∀ y i, φ (values y i) = c (residuePoint ((rep γ).val.mulVec y.toAdd)) i) ∧
    let raw := fun t => productJet J₀ (fun y a => MvPolynomial.map (eval₂Hom (algebraMap L K) (values y))
      (threeGridTaylor (threeGridManyFieldN6 r₁ r₂ g₂) (q t) a))
    (∀ t (x : (Label I J × Fin 5) → K), (raw t).map (eval x) =
      productJet J₀ (fun y a => eval x (MvPolynomial.map (eval₂Hom (algebraMap L K) (values y))
        (threeGridTaylor (threeGridManyFieldN6 r₁ r₂ g₂) (q t) a)))) ∧
    ∀ (σ₀ : K →ₐ[ℚ] ℂ)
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
    let places := primesOverFinset v₀ (𝓞 K)
    let Kv := receiveField K 3 v₀
    let embed := fun v => algebraMap K (receiveField K 3 v₀ v)
    ∀ (hfield : (Module.finrank ℚ K:ℝ) + Q484.Division.rootDiscr K ≤ (M i₀:ℝ)^e₁)
    (fw : Q484.Local.complexBallApproximation K)
    (ρ : ∀ v, E →+* Kv v)
    (hcompat : ∀ v x, ρ v (ι x) = embed v (algebraMap L K x))
    (hZ : ∀ v r w a b, ‖embed v (left r w a b)‖ ≤ (2:ℝ)^((m:ℝ)*R^u)),
    let IX := JetIndex d J₀ × G
    let limit := scale*R^(b₀-1)
    let point := fun v x => ρ v (Γ x)
    ∀ (perm : Ideal (𝓞 K) → Equiv.Perm IX)
    (hscale : 0 ≤ scale)
    (badAt : ↥places → Finset G) (c : ℕ) (count : ∀ v, (badAt v).card ≤ c) (H cost : ℝ)
    (hH : 0 ≤ H) (hlim : H ≤ limit) (hcost : cost ≤ limit)
    (hd : ∀ u i j, (raw u i j).totalDegree ≤ ⌊scale*R^b₀⌋₊)
    (hnorm : ∀ v (u : Ω) i j, ‖embed v (left u.1 u.2 i j)‖ ≤ (2:ℝ)^H)
    (rawJoint : jointEnvelope (K:=K) (fun z => ∃ u i j d, (raw u i j).coeff d = z) cost)
    (rawBound : ∀ u (σ : K →+* ℂ) i j d, ‖σ ((raw u i j).coeff d)‖ ≤ (2:ℝ)^limit),
    let sample := fun (v : ↥places) u => ((waveShear (perm v.val) (raw u)).map
      (MvPolynomial.map (embed v))).map (MvPolynomial.eval (point v))
    ∀ (caps : ∀ v u (i : IX), i.2 ∈ badAt v → ∀ j, ‖sample v u i j‖ ≤ (2:ℝ)^H)
    (error : ∀ v (u : Ω) (i : IX), i.2 ∉ badAt v → ∀ j,
      ‖embed v (left u.1 u.2 i j) - sample v u i j‖ ≤ (2:ℝ)^(-40 * scale))
    (base extra : ℝ) (hsplit : K₀ = base + extra)
    (a₀ a₁ : ℕ) (hs : 1 ≤ R)
    (ha : (2:ℝ)^30*a₀ ≤ base) (ha₁ : (2:ℝ)^30*a₁ ≤ extra)
    (hb : Fintype.card (JetIndex d J₀)*c*⌊R⌋₊^31 ≤ a₁ * Fintype.card IX)
    (hside : (3 * (ℓ * ⌊R⌋₊^40) : ℕ) ≤ scale*R^C₀)

    (linear : Ideal (𝓞 K) → (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (hperm : ∀ v ∈ places, ∀ i, (perm v i).1 = i.1 ∧ (perm v i).2.toAdd = (linear v).val.mulVec i.2.toAdd)
    (hbudget : 2*d+2 ≤ a₀),
    ¬ NodeGrid L M D k d 3 e₁ E₀ K₀ C₀ accuracy (Label I J × Fin 5) origin tensor b₀ cGrid k u T A C i₀ matrix tangent S ι Γ v₀

theorem threeGridZeroStrongPatchedN7 {I J F E : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [Field F] [NumberField F] [Algebra F ℂ]
    (L : IntermediateField F ℂ) [NumberField L] [Field E] {k₀ d : ℕ}
    (w : J → Fin (k₀+1) → I × Fin 4) (first : Fin (k₀+1)) (e : Coord I J ≃ Fin d)
    (A₀ : I × Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (weight : J × (Fin (k₀+1) → Fin 2) → L)
    (Ω₀ : Label I J → Matrix (Fin 2) (Fin 2) ℂ)
    (M D : ℕ → ℕ) (e₁ : ℕ) (E₀ K₀ C₀ accuracy : ℝ)
    (tensor : (Fin (k₀+1) → Fin d) → MvPolynomial (Label I J × Fin 5) L)
    (b₀ cGrid u T A C : ℝ) (i₀ : ℕ)
    (S : AddSubgroup ((Fin (k₀+1) → Fin d) → ZMod (M i₀^(k₀+1))))
    (ι : L →+* E) (Γ : Label I J × Fin 5 → E)
    (v₀ : Ideal (𝓞 L)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(3 : ℤ)})] :
    (∀ i, IsUnit (Ω₀ i).det) →
    ThreeGridZeroStrongPatchedN7 L w first e A₀ weight Ω₀ M D e₁ E₀ K₀ C₀ accuracy tensor b₀ cGrid u T A C i₀ S ι Γ v₀ := by

  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro hΩ
  unfold ThreeGridZeroStrongPatchedN7
  intro δ k origin matrix tangent m N β R J₀ slots G nz ne K _ _ _ _ ℓ H₁ bits scale sz Ω rep σ pp coords regular z wdir r₁ r₂ base hl hr hn hm g₂ q hg₂ cut ht region η deg bits₀ ρ margin radius dirCost hw hz hη hρ hδ hu ha hcut cost hB hd hK hm₃ hJ hbits hmain htube data

  have step : ThreeGridZeroDReadStrongN7 L w first e A₀ weight Ω₀ M D e₁ E₀ K₀ C₀ accuracy tensor b₀ cGrid u T A C i₀ S ι Γ v₀ :=
    threeGridZeroDReadStrongN7 L w first e A₀ weight Ω₀ M D e₁ E₀ K₀ C₀ accuracy tensor b₀ cGrid u T A C i₀ S ι Γ v₀ hΩ
  unfold ThreeGridZeroDReadStrongN7 at step
  obtain ⟨values,coords',good,hzero,orbit,evalRaw,run⟩ :=
    step (K := K) (deg := deg) ℓ H₁ bits rep σ pp coords regular base hl hr hn hm g₂ q hg₂ cut ht hw hz hη hρ hδ hu ha hcut cost hB hd hK hm₃ hJ hbits hmain htube data
  refine ⟨values,coords',good,hzero,orbit,?_⟩
  intro raw
  refine ⟨evalRaw,?_⟩
  intro σ₀ hindex U V hDM h₀ hsampled ζ hζ hroot B hB₀ hB' hU hV left bad hbad hleft hjoint hsize places Kv embed hfield fw φ hcompat hZ IX limit point perm hscale badAt c₁ count H fee hH hlim hcost hdeg hnorm rawJoint rawBound sample caps error base₀ extra hsplit a₀ a₁ hs ha₀ ha₁ hb hside linear hperm hbudget
  obtain ⟨original,hdel,ho,htail⟩ :=
    threeGridZeroPatchN7 (d := d) (J := J₀) (scale := scale) embed
      (fun r : Ω => left r.1 r.2) sample badAt count hnorm caps error
  have corr := threeGridZeroTrimN7 raw (fun v : ↥places => perm v.val) fee limit rawJoint rawBound
  refine run σ₀ hindex U V hDM hsampled ζ hζ hroot hB₀ hB' hU hV left hbad hleft hjoint hsize hfield fw φ hcompat hZ perm (fun r => left r.1 r.2) 1 1
    (fun r w => (Matrix.mul_one _).symm) original (Fintype.card (JetIndex d J₀)*c₁) H fee hH hlim hcost hdeg hdel ?_ corr.2 htail ?_ corr.1 base₀ extra hsplit a₀ a₁ hs ha₀ ha₁ ?_ hside linear hperm hbudget
  · intro v u i j
    rw [Matrix.mul_one]
    exact hnorm v u i j
  · intro v u
    exact threeGridZeroTrimLocalN7 (perm v.val) (embed v) (original v u) (sample v u) hscale hH (ho v u) (htail v u)
  · simpa only [sub_self, Matrix.rank_zero, mul_zero, add_zero] using hb
#print axioms threeGridZeroStrongPatchedN7
end Q484.Crystal.NeroFirstCopy
