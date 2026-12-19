import Q484.MixedSlots.ThreeGridZeroStrongPatchedN7
import Q484.MixedSlots.ThreeGridRegularMatch23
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
def ThreeGridRegularPatched23 {I J F E : Type} [Fintype I] [DecidableEq I] [Fintype J]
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
    (σ : K →ₐ[L] ℂ) {Ext : Type} [Field Ext] [Algebra L Ext] [DecidableEq Ext] [Algebra Ext ℂ]
    [Algebra K Ext] [IsScalarTower L K Ext] [Normal L K] [Normal L Ext] [IsGalois K Ext]
    (curves : Label I J → WeierstrassCurve.Affine L) (betti : ∀ i, CurveBetti (curves i) Ext)
    (aux : Fin 6 ≃ Fin 3 × Fin 2)
    (act : ∀ (g : Ext ≃ₐ[L] Ext) i (x : Fin d → ZMod N) k,
      (rep (g.restrictNormal K)).val.mulVec x ((threeGridSlotN6 e) i k) =
        ((betti i).finiteMatrix N (NeZero.ne N) g).mulVec (fun l => x ((threeGridSlotN6 e) i l)) k)
    (hi : ∀ i, LinearIndependent ℝ ![(betti i).Λ (1,0),(betti i).Λ (0,1)])
    (param : ∀ i, threeShiftParam (E := fun _ => curves i) (fun _ => betti i) (fun _ => hi i) 0)
    (htan : (receiveMatrix e δ (fun i => δ • (Ω₀ i)⁻¹)).det ≠ 0)
    (hper : ∀ i, Ω₀ i = threeShiftPeriods (E := fun _ => curves i)
      (fun _ => betti i) (fun _ => hi i) 0)
    (budget : Fintype.card (Label I J) * ⌊R⌋₊^40 ≤ N^2)
    (hσ : ∀ a, σ a = algebraMap Ext ℂ (algebraMap K Ext a)),
    let trip := fun i : (Label I J) => (fun _ : Fin 3 => betti i)
    let pp := fun i : (Label I J) => threeShiftPair (E := fun _ => curves i) (trip i) (fun _ => hi i) 0
    let coords := fun (x : Fin d → Fin N) (ij : (Label I J) × Fin 3) =>
      let i := ij.1
      threeGridVector (threeShiftPair (E := fun _ => curves i) (trip i) (fun _ => hi i))
        (threeShiftArgument (E := fun _ => curves i) (trip i) aux)
        (threeShiftArgumentSecond aux (threeShiftPeriods (E := fun _ => curves i) (trip i) (fun _ => hi i)))
        (fun k => (gridPoint (fun a => x ((threeGridSlotN6 e) i (aux a).2)) k : ℂ)) (0,ij.2)
    let regular : (Fin d → Fin N) → Prop := fun x : Fin d → Fin N => ∀ i, ((x ((threeGridSlotN6 e) i 0)).val : ZMod N) ≠ 0 ∨
      ((x ((threeGridSlotN6 e) i 1)).val : ZMod N) ≠ 0
    let z := fun i => threeGridDReadN7 e δ tangent i 0
    let wdir := fun i => threeGridDReadN7 e δ tangent i 1
    let r₁ := fun i j => matrix (threeGridDSlotN7 e i 0) j
    let r₂ := fun i j => matrix (threeGridDSlotN7 e i 1) j
    ∀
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

theorem threeGridRegularPatched23 {I J F E : Type} [Fintype I] [DecidableEq I] [Fintype J]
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
    ThreeGridRegularPatched23 L w first e A₀ weight Ω₀ M D e₁ E₀ K₀ C₀ accuracy tensor b₀ cGrid u T A C i₀ S ι Γ v₀ := by

  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro hΩ
  unfold ThreeGridRegularPatched23
  intro δ k origin matrix tangent m N β R J₀ slots G nz ne K _ _ _ _ ℓ H₁ bits scale sz Ω rep σ Ext _ _ _ _ _ _ _ _ _ curves betti aux act hi param htan hper budget hσ trip pp coords regular z wdir r₁ r₂
  have base := threeGridRegularMatch23 (Vars := Label I J × Fin 5) (J := J₀) (m := m)
    (L := ℓ) (H := H₁) (bits := bits) (R := ⌊R⌋₊)
    curves betti e (Equiv.refl G) (Equiv.refl G) rep aux act hi param δ Ω₀ hΩ htan hper budget σ hσ
  have step : ThreeGridZeroStrongPatchedN7 L w first e A₀ weight Ω₀ M D e₁ E₀ K₀ C₀ accuracy tensor b₀ cGrid u T A C i₀ S ι Γ v₀ := threeGridZeroStrongPatchedN7 L w first e A₀ weight Ω₀ M D e₁ E₀ K₀ C₀ accuracy tensor b₀ cGrid u T A C i₀ S ι Γ v₀ hΩ
  unfold ThreeGridZeroStrongPatchedN7 at step
  exact step (K := K) ℓ H₁ bits rep σ pp coords regular base
#print axioms threeGridRegularPatched23
end Q484.Crystal.NeroFirstCopy
