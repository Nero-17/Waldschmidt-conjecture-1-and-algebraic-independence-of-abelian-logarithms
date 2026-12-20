import Q484.MixedSlots.ThreeShiftJointCostN6
import Q484.HeightFull.ChosenJetIdealRows
namespace Q484.MixedSlots
open Q484.Mixed
open Q484.CompareFull Q484.Arch Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F]
variable {k d m : ℕ} [NeZero (m^k)]
local notation "G" => Multiplicative (Fin d → ZMod (m^k))
local notation "Copies" => Fin ⌈(X m)^3⌉₊
local notation "R₀" => (Fin k × Copies)
local notation "A₀" => (JetIndex d (jetOrder m) × G)
local notation "I₀" => (JetIndex d (jetOrder m) × (Fin d → Fin (m^k)))

open Q484.ChartPhysical Q484.FourierCut

open Q484.OneEquation Q484.TraceComplex Q484.OnePlaceFull Q484.ExtensionsFull
open scoped NumberField

attribute [local instance] jetAdditive
open Q484.Local Q484.AddChange NumberField IsDedekindDomain Q484.Division
theorem threeShiftIdealModelN6 {L : Type} [Field L] [NumberField L] [NumberField F]
    [Algebra L F] [IsScalarTower ℚ L F] [Nonempty Copies]
    (D : ℝ) (e₁ power c₀ : ℕ) (E C₀ u T A : ℝ)
    (S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k)))
    (g : (F ≃ₐ[L] F) → (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ)
    (direction : (Fin k → Fin d) → ℂ)
    (σ : F →ₐ[ℚ] ℂ) (imag : L) (himag : imag^2 = -1)
    (idx : Fin (k*(⌈X m^3⌉₊*d)) ≃ Fin k × Copies × Fin d)
    (M V : Fin k → Matrix (Fin d) (Fin d) ℂ) (hVM : ∀ t, V t * M t = 1)
    (h₀ : (Fin k → Fin d) → F)
    (hdir : globalFullTransform M (fun i => σ (h₀ i)) = direction)
    (ζ : F) (hζ : σ ζ = ZMod.stdAddChar (1 : ZMod (m^k))) (hroot : ζ ^ (m^k) = 1)
    (B b : ℝ) (hB : 1 ≤ B) (hB' : B ≤ (m:ℝ)^A) (hb : 1 ≤ b) (hb' : b ≤ (m:ℝ)^A)
    (hM : ∀ t i j, ‖M t i j‖ ≤ B) (hV : ∀ t i j, ‖V t i j‖ ≤ B)
    (hdv : ∀ i, (c₀:F)*h₀ i ∈ (integralClosure ℤ F).toSubring)
    (hall : ∀ ψ : F →+* ℂ, ∀ i, ‖ψ (h₀ i)‖ ≤ b) (hb₁ : b ≤ (m:ℝ)^power)
    [Fintype (BoundedFrequency d m)] (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 L)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (values : R₀ × BoundedFrequency d m → G → (Fin d → ℕ) → F)
    (left : R₀ → BoundedFrequency d m → Matrix A₀ A₀ F)
    (hraw : ∀ r w, left r w = productJet (jetOrder m) (values (r,w)))
    (bad : ℕ)
    (hdeleted : (bad:ℝ)*(smoothR m)^31 ≤ Fintype.card A₀)
    (hleft : ∀ (χ : G → G →* Fˣ), (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
      ∀ (r : R₀) (w : BoundedFrequency d m), ∃ L' E' : Matrix A₀ A₀ ℂ,
      (left r w).map σ.toRingHom = frequencyIdeal σ.toRingHom (fun _ => χ) divisionQ
        divisionQ_bijective (fun a => M a.1) (jetOrder m) r w + L' + E' ∧
      L'.rank ≤ bad ∧ ∀ i j, ‖E' i j‖ ≤ (2:ℝ)^(-((m:ℝ)*(smoothR m)^T)))
    (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (m:ℝ)^e₁)
    (fw : Q484.Local.complexBallApproximation F)
    (ℓ a c : ℕ) (hl : 0 < ℓ) (hs : 1 ≤ smoothR m)
    (hn : ℓ * ⌊smoothR m⌋₊ ^ 40 ≤ m^k)
    (hc : 2+2*(c:ℝ) ≤ smoothR m)
    (recv : ℝ)
    (sample : Finset G) (p bits : ℕ) (exc : FinitePlace F → Finset G)
    (bad' : InfinitePlace F → Finset G) (H : ℝ)
    (loss recvHeight aMax : ℝ)
    (rowDen : G → Ideal (𝓞 F)) (jointDen : Ideal (𝓞 F))
    (r : G → InfinitePlace F → ℝ) (s : InfinitePlace F → ℝ)
    (hrowDen : ∀ y, rowDen y ≠ ⊥) (hjointDen : jointDen ≠ ⊥)
    (hclear : ∀ u y (k : Fin d → ℕ), (∑ j,k j) ≤ (jetOrder m) →  IdealClears (rowDen y) (values u y k))
    (hr : ∀ y v, 0 ≤ r y v) (hsp : ∀ v, 0 ≤ s v)
    (hallrow : ∀ (v : InfinitePlace F) u y (k : Fin d → ℕ), (∑ j,k j) ≤ (jetOrder m) → 
      ‖v.embedding (values u y k)‖ ≤ Real.exp (r y v))
    (hgood : ∀ (v : InfinitePlace F) u y, y ∉ bad' v → ∀ (k : Fin d → ℕ), (∑ j,k j) ≤ (jetOrder m) → 
      ‖v.embedding (values u y k)‖ ≤ Real.exp (s v))
    (hord : ∀ v ∉ receivingPlaces F place, ∀ y, y ∉ exc v → ∀ n : ℕ,
      rowDen y ≤ v.maximalIdeal.asIdeal ^ n → jointDen ≤ v.maximalIdeal.asIdeal ^ n)
    (hrec : ∀ (v : ↥(receivingPlaces F place)) u y, y ∉ exc v.val →
      ∀ (k : Fin d → ℕ), (∑ j,k j) ≤ (jetOrder m) → 
      ‖algebraMap F (receiveField F prime place ((receivingIndex F place).symm v)) (values u y k)‖ ≤
        (2:ℝ)^recvHeight)
    (hcost : ∀ y, normalizedLogNorm (rowDen y) + coefficientCost ∅ (fun _ => 0) (r y) ≤ H)
    (budget :
      sample.Nonempty ∧ p^2 ≤ sample.card ∧ (smoothR m)^31 ≤ (p:ℝ) ∧
      (∀ l x, (sample.filter fun y => x+y ∈ exc l).card ≤ c) ∧
      (∀ l x, (sample.filter fun y => x+y ∈ bad' l).card ≤ c) ∧
      0 ≤ H ∧ ballThreshold F + sample.card * H ≤ bits * Real.log 2 ∧
      0 ≤ loss ∧ 1 + c * (((sample.card : ℝ)+1)^c * (((sample.card : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ loss ∧
      0 ≤ recvHeight ∧ (∀ v, s v / Real.log 2 ≤ aMax) ∧
      (bits + ((normalizedLogNorm jointDen + coefficientCost ∅ (fun _ => 0) s) / Real.log 2 + recvHeight) +
        Real.log ((sample.card.factorial : ℝ) ^ c) / Real.log 2 + loss) * Real.log 2 ≤ ((m:ℝ)*(smoothR m)^u*Real.log 2) ∧
      max ((2 : ℝ)^bits) ((2 : ℝ)^recvHeight * (sample.card.factorial : ℝ)^c) ≤ (2:ℝ)^recv ∧
      (2:ℝ)^aMax + c * (((sample.card:ℝ)+1)^c * ((2:ℝ)^aMax * ((sample.card:ℝ)+1)^c + 1)) ≤ (2:ℝ)^((m:ℝ)*(smoothR m)^u)) :
    let R := ⌊smoothR m⌋₊
    let P := (m:ℝ)*D^(2*exponent d k)
    (3 * (ℓ * R ^ 40) : ℕ) ≤ P*(smoothR m)^C₀ →
    (∀ γ : F ≃ₐ[L] F, γ ≠ 1 →
      let τ := (orbitEmbedding σ γ).toRingHom
      ∃ U W : Fin k → Matrix (Fin d) (Fin d) ℂ,
      (∀ t, W t * U t = 1) ∧
      globalFullTransform U (fun i => τ (h₀ i)) = direction ∧
      (∀ t i j, ‖U t i j‖ ≤ (m:ℝ)^power) ∧
      (∀ t i j, ‖W t i j‖ ≤ (m:ℝ)^power) ∧
      ∀ r w,
      let basis := signedColumns (jetOrder m) (fun x : G => gridPoint (residuePoint ((g γ).val.mulVec x.toAdd)))
        (symbolDirections (U r.1)) (frequency (N := m^k) (fun i : JetIndex d (jetOrder m) => i.val))
      ∃ (inv : Matrix I₀ A₀ ℂ) (err : Matrix A₀ A₀ ℂ) (block Z : Matrix I₀ I₀ ℂ),
      inv * basis = 1 ∧
      inv * ((left r w).map τ - err) * basis = block + Z ∧
      (∀ x y, frequencyBox ℓ R x ≠ frequencyBox ℓ R y → block x y = 0) ∧
      Z.rank * R^31 ≤ a * Fintype.card A₀ ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ (2:ℝ)^(-(P*(smoothR m)^(2:ℝ))) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) block‖ ≤ 2^(P*(smoothR m)^C₀)) →
    ThreeModelAt L F k d m D e₁ power c₀ E ((2:ℝ)^30*a + 2^30*(2*c:ℕ)) C₀ u T A 1 S g direction := by
  intro R P hside boxes
  have data := chosenJetIdealRows prime place (jetOrder m) (fun z y k (_ : Unit) => values z y k)
    (smoothR m) c ((m:ℝ)*(smoothR m)^u*Real.log 2) recv ((m:ℝ)*(smoothR m)^u)
    sample p bits exc bad' H loss recvHeight aMax rowDen jointDen r s hrowDen hjointDen
    (fun z y k hk _ => hclear z y k hk) hr hsp
    (fun v z y k hk _ => hallrow v z y k hk)
    (fun v z y hy k hk _ => hgood v z y hy k hk) hord
    (fun v z y hy k hk _ => hrec v z y hy k hk) hcost budget
  exact threeShiftJointCostN6 D e₁ power c₀ E C₀ u T A S g direction σ imag himag
    idx M V hVM h₀ hdir ζ hζ hroot B b hB hB' hb hb' hM hV hdv hall hb₁ prime place values
    left hraw bad hdeleted hleft hfield fw ℓ a c hl hs hn hc recv data hside boxes

#print axioms threeShiftIdealModelN6
end Q484.MixedSlots
