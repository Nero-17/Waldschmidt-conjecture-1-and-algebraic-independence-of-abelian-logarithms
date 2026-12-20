import Q484.MixedSlots.ThreeShiftBudgetModelN6
import Q484.MixedSlots.ThreeShiftJointCostN6
import Q484.MixedSlots.ThreeShiftLargeN6
import Q484.MixedSlots.ThreeShiftFrequencyN6
attribute [local instance] Q484.MixedSlots.jetAdditive
namespace Q484.MixedSlots
open Q484.Mixed Q484.Local
open Q484.CompareFull Q484.Arch Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false

variable {k d m : ℕ}






open Q484.ChartPhysical Q484.FourierCut

open Q484.OneEquation Q484.TraceComplex Q484.OnePlaceFull Q484.ExtensionsFull
open scoped NumberField

open Filter
open Q484.Local Q484.AddChange NumberField IsDedekindDomain Q484.Division
theorem threeShiftJointBudgetN6 {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    (base : (Fin k → Fin d) → L) (Y₀ : Matrix (Fin d) (Fin d) ℂ) (hdet : Y₀.det ≠ 0) :
    ∃ c₀ : ℕ, 0 < c₀ ∧ ∀ (A : ℝ) (power : ℕ), 0 < A → 0 < power →
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (m^k)] {F : Type} [Field F] [NumberField F]
    [Algebra L F] [IsScalarTower ℚ L F] [Nonempty (Fin ⌈(X m)^3⌉₊)]
    (D : ℝ) (e₁ : ℕ) (E C₀ u T : ℝ)
    (g : (F ≃ₐ[L] F) → (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ)
    (σ : F →ₐ[ℚ] ℂ) (hσ : ∀ z, σ (algebraMap L F z) = algebraMap L ℂ z)
    (imag : L) (himag : imag^2 = -1)
    (ζ : F) (hζ : σ ζ = ZMod.stdAddChar (1 : ZMod (m^k))) (hroot : ζ ^ (m^k) = 1)
(prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 L)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (values : ((Fin k × (Fin ⌈(X m)^3⌉₊))) × BoundedFrequency d m → (Multiplicative (Fin d → ZMod (m^k))) → (Fin d → ℕ) → F)
    (bad : ℕ)
    (hdeleted : (bad:ℝ)*(smoothR m)^31 ≤ Fintype.card ((JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k))))))
    (hleft : ∀ (χ : (Multiplicative (Fin d → ZMod (m^k))) → (Multiplicative (Fin d → ZMod (m^k))) →* Fˣ), (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
      ∀ (r : ((Fin k × (Fin ⌈(X m)^3⌉₊)))) (w : BoundedFrequency d m), ∃ L' E' : Matrix ((JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k))))) ((JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k))))) ℂ,
      (productJet (jetOrder m) (values (r,w))).map σ.toRingHom = frequencyIdeal σ.toRingHom (fun _ => χ) divisionQ
        divisionQ_bijective (fun _ => Y₀.transpose) (jetOrder m) r w + L' + E' ∧
      L'.rank ≤ bad ∧ ∀ i j, ‖E' i j‖ ≤ (2:ℝ)^(-((m:ℝ)*(smoothR m)^T)))
    (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (m:ℝ)^e₁)
    (fw : Q484.Local.complexBallApproximation F)
    (ℓ a c : ℕ) (hl : 0 < ℓ) (hs : 1 ≤ smoothR m)
    (hn : ℓ * ⌊smoothR m⌋₊ ^ 40 ≤ m^k)
    (hc : 2+2*(c:ℝ) ≤ smoothR m)
    (sample : Finset (Multiplicative (Fin d → ZMod (m^k)))) (p : ℕ) (exc : FinitePlace F → Finset (Multiplicative (Fin d → ZMod (m^k))))
    (bad' : InfinitePlace F → Finset (Multiplicative (Fin d → ZMod (m^k)))) (H : ℝ)
    (recvHeight aMax : ℝ)
    (rowDen : (Multiplicative (Fin d → ZMod (m^k))) → Ideal (𝓞 F)) (jointDen : Ideal (𝓞 F))
    (r : (Multiplicative (Fin d → ZMod (m^k))) → InfinitePlace F → ℝ) (s : InfinitePlace F → ℝ)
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
    (sparse : sample.Nonempty ∧ p^2 ≤ sample.card ∧ (smoothR m)^31 ≤ (p:ℝ) ∧
      (∀ l (x : Multiplicative (Fin d → ZMod (m^k))), (sample.filter fun y => x+y ∈ exc l).card ≤ c) ∧
      (∀ l (x : Multiplicative (Fin d → ZMod (m^k))), (sample.filter fun y => x+y ∈ bad' l).card ≤ c))
    (hH : 0 ≤ H) (hrecv : 0 ≤ recvHeight) (ha : 0 ≤ aMax)
    (hmax : ∀ v, s v / Real.log 2 ≤ aMax),
    let Z := (m:ℝ)*(smoothR m)^u/4
    1 ≤ Z →
    ballThreshold F + sample.card * H ≤ (Z-1)*Real.log 2 →
    (normalizedLogNorm jointDen + coefficientCost ∅ (fun _ => 0) s) / Real.log 2 + recvHeight ≤ Z →
    recvHeight ≤ Z → aMax ≤ Z →
    1 + c * (((sample.card : ℝ)+1)^c * (((sample.card : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ Z →
    Real.log ((sample.card.factorial : ℝ)^c) / Real.log 2 ≤ Z →
    let R := ⌊smoothR m⌋₊
    let P := (m:ℝ)*D^(2*exponent d k)
    (3 * (ℓ * R ^ 40) : ℕ) ≤ P*(smoothR m)^C₀ →
    (∀ γ : F ≃ₐ[L] F, γ ≠ 1 →
      let τ := (orbitEmbedding σ γ).toRingHom
      ∀ r w,
      let basis := signedColumns (jetOrder m) (fun x : (Multiplicative (Fin d → ZMod (m^k))) => gridPoint (residuePoint ((g γ).val.mulVec x.toAdd)))
        (symbolDirections Y₀.transpose) (frequency (N := m^k) (fun i : JetIndex d (jetOrder m) => i.val))
      ∃ (inv : Matrix ((JetIndex d (jetOrder m) × (Fin d → Fin (m^k)))) ((JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k))))) ℂ) (err : Matrix ((JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k))))) ((JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k))))) ℂ) (block Z : Matrix ((JetIndex d (jetOrder m) × (Fin d → Fin (m^k)))) ((JetIndex d (jetOrder m) × (Fin d → Fin (m^k)))) ℂ),
      inv * basis = 1 ∧
      inv * ((productJet (jetOrder m) (values (r,w))).map τ - err) * basis = block + Z ∧
      (∀ x y, frequencyBox ℓ R x ≠ frequencyBox ℓ R y → block x y = 0) ∧
      Z.rank * R^31 ≤ a * Fintype.card ((JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k))))) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ (2:ℝ)^(-(P*(smoothR m)^(2:ℝ))) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) block‖ ≤ 2^(P*(smoothR m)^C₀)) →
    ThreeModelAt L F k d m D e₁ power c₀ E ((2:ℝ)^30*a + 2^30*(2*c:ℕ)) C₀ u T A 1 ⊥ g ((Q484.Tensor.tensorMatrix k Y₀).mulVec (algebraMap L ℂ ∘ base)) := by

  obtain ⟨c₀,hc₀,b,hb,all⟩ := threeShiftFixedBoundsN6 base
  obtain ⟨V,B,hVM,hB,hM,hV,event⟩ := threeShiftInverseBoundsN6 Y₀ hdet
  refine ⟨c₀,hc₀,?_⟩
  intro A power hA hp
  filter_upwards [event id tendsto_id b A power hA hp] with m hm
  intro _ F _ _ _ _ _ D e₁ E C₀ u T g σ hσ imag himag ζ hζ hroot
    prime _ place _ _ values bad hdeleted hleft hfield fw ℓ a c hl hs hn hc sample p exc bad' H recvHeight aMax rowDen jointDen r s
    hrowDen hjointDen hclear hr hsp hallrow hgood hord hrec hcost sparse hH hrecv ha hmax
    Z hZ hcap hjoint hrecvZ haZ hslot hfac R P side boxes
  letI := finiteShiftFreqN6 d m
  letI : Fintype (BoundedFrequency d m) := Fintype.ofFinite _
  let idx : Fin (k*(⌈X m^3⌉₊*d)) ≃ Fin k × Fin ⌈X m^3⌉₊ × Fin d :=
    Fintype.equivOfCardEq (by simp)
  have dir := threeShiftTensorN6 σ hσ Y₀ base
  refine threeShiftBudgetModelN6 D e₁ power c₀ E C₀ u T A ⊥ g _ σ imag himag idx
    (fun _ => Y₀.transpose) (fun _ => V) (fun _ => hVM)
    (fun i => algebraMap L F (base i)) dir.1 ζ hζ hroot B b hB hm.1 hb hm.2.1
    (fun _ => hM) (fun _ => hV) (all F).1 (all F).2 hm.2.2.2 prime place values
    (fun r w => productJet (jetOrder m) (values (r,w))) (fun _ _ => rfl) bad hdeleted hleft
    hfield fw ℓ a c hl hs hn hc sample p exc bad' H recvHeight aMax rowDen jointDen r s
    hrowDen hjointDen hclear hr hsp hallrow hgood hord hrec hcost sparse hH hrecv ha hmax
    hZ hcap hjoint hrecvZ haZ hslot hfac side ?_
  intro γ hg
  exact ⟨_,fun _ => V,fun _ => hVM,dir.2 γ,fun _ i j => (hM i j).trans hm.2.2.1,
    fun _ i j => (hV i j).trans hm.2.2.1,boxes γ hg⟩

#print axioms threeShiftJointBudgetN6
end Q484.MixedSlots


