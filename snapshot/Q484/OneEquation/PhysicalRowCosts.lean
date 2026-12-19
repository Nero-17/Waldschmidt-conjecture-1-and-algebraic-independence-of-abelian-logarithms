import Q484.OneEquation.PhysicalSource
import Q484.MixedFull.JetRowCosts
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
variable {I₁ T₂ : Type} [Fintype I₁] [Fintype T₂] [DecidableEq I₁] [DecidableEq T₂] [Nonempty (I₁ ⊕ T₂)]


open Q484.OneEquation Q484.ChartPhysical Q484.FourierCut Q484.Arch
set_option linter.unusedVariables false
open Q484.Readout
private theorem finitePhysicalFreq (d m : ℕ) : Finite (BoundedFrequency d m) := by
  let f : BoundedFrequency d m → Fin d → Fin (2*m+1) :=
    fun x i => ⟨(x.val i + (m:ℤ)).toNat, by have := x.property i; omega⟩
  apply Finite.of_injective f
  intro x y he
  apply Subtype.ext
  funext i
  have hx := x.property i
  have hy := y.property i
  have he' : (x.val i + (m:ℤ)).toNat = (y.val i + (m:ℤ)).toNat :=
    congrArg Fin.val (congrFun he i)
  omega

def PhysicalRowCosts {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K]
    [Algebra L K] [IsScalarTower ℚ L K]
    (p : ℕ) [Fact p.Prime] (v₀ : Ideal (𝓞 L)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (k d m : ℕ) (ιe : Fin d ≃ Letter (I₁ ⊕ T₂)) (θ D K₀ C₀ u T C : ℝ)
    (τ : ℂ) (U₀ : Matrix (I₁ ⊕ T₂) (I₁ ⊕ T₂) ℂ) (v₁ : (I₁ ⊕ T₂) → ℂ)
    (σ₀ : K →ₐ[ℚ] ℂ) (ζ : K)
    {V : Type} [AddCommGroup V] [DistribMulAction (K ≃ₐ[L] K) V]
    (label : (I₁ ⊕ T₂ → ZMod (m^k)) →+ V)
    (hi : Function.Injective label)
    (ho : ∀ y, m^k • y = 0 → ∃ x, label x = y)
    (Q : V) (hf : ∀ gal₀ : K ≃ₐ[L] K, gal₀ • (m^k • Q) =
       m^k • Q) : Prop :=
    let N := m ^ k
    let β := Fin ⌈X m^3⌉₊
    let R := smoothR m
    let J₀ := jetOrder m
    letI : Finite (BoundedFrequency d m) := finitePhysicalFreq d m
    letI : Fintype (BoundedFrequency d m) := Fintype.ofFinite _
    ∀ target : Prop, (∀ [NeZero N] [Nonempty β]
    (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod N)) (hroot : ζ ^ N = 1)
    (rows : BoundedFrequency d m → FullGrid (I₁ ⊕ T₂) N → (Fin d → ℕ) → K),
    let W := FullGrid (I₁ ⊕ T₂) N
    let Y₀ := JetIndex d J₀ × W
    ∀ (c : ℕ) (old recv : ℝ)
    (bad : BoundedFrequency d m → Finset (FullGrid (I₁ ⊕ T₂) N))
    (deleted : ℕ) (hbad : (deleted:ℝ) ≤ old*(R^30)⁻¹*Fintype.card Y₀)
    (hC : 2*(c:ℝ) ≤ (C-old)*R)
    (hcount : ∀ w, Fintype.card (JetIndex d J₀) * (bad w).card ≤ deleted)
    (hrow : ∀ w, ∀ y ∉ bad w, ∀ j, (∑ i, j i) < J₀ →
      ‖σ₀ (rows w y j) - mixedMode ιe ((periodDiagonal τ U₀ * jetMatrix v₁).submatrix ιe ιe)ᵀ w y j‖ ≤
        (2:ℝ)^(-((m:ℝ)*R^T)))
    (rowCost : jetRowCosts p v₀ J₀ (fun w y j (_ : Unit) => rows w y j) R c
      ((m:ℝ)*R^u*Real.log 2) recv ((m:ℝ)*R^u)),
    let scale := (m:ℝ)*D^((1+θ)*exponent d k)
    ∀ (ℓ a a₁ : ℕ) (hl : 0 < ℓ) (hs : 1 ≤ R)
    (hn : ℓ * ⌊R⌋₊ ^ 40 ≤ N)
    (hrank : 2*c ≤ a₁)
    (hK : K₀ = (2:ℝ)^30*a + 2^30*a₁),
    let Rₛ := ⌊R⌋₊
    let Pₛ := scale
    (3 * (ℓ * Rₛ ^ 40) : ℕ) ≤ Pₛ*(R)^C₀ →
    ℓ ≤ m^2 → 2*d+2 ≤ a →
    (∀ gal₀ : K ≃ₐ[L] K, gal₀ ≠ 1 → ∀ w,
      RawOrbit ιe label hi ho Q hf J₀ m ℓ Rₛ gal₀ (orbitEmbedding σ₀ gal₀).toRingHom
        ((periodDiagonal τ U₀ * jetMatrix v₁).submatrix ιe ιe)ᵀ (rows w)
        ((2:ℝ)^(-(Pₛ*R^(2:ℝ)))) (2^(Pₛ*R^C₀))) →
    target) → target

theorem physicalSourceOfCosts {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K]
    [Algebra L K] [IsScalarTower ℚ L K]
    (p : ℕ) [Fact p.Prime] (v₀ : Ideal (𝓞 L)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (k d m : ℕ) (ιe : Fin d ≃ Letter (I₁ ⊕ T₂)) (θ D K₀ C₀ u T C : ℝ)
    (τ : ℂ) (U₀ : Matrix (I₁ ⊕ T₂) (I₁ ⊕ T₂) ℂ) (v₁ : (I₁ ⊕ T₂) → ℂ)
    (σ₀ : K →ₐ[ℚ] ℂ) (ζ : K)
    {V : Type} [AddCommGroup V] [DistribMulAction (K ≃ₐ[L] K) V]
    (label : (I₁ ⊕ T₂ → ZMod (m^k)) →+ V)
    (hi : Function.Injective label)
    (ho : ∀ y, m^k • y = 0 → ∃ x, label x = y)
    (Q : V) (hf : ∀ gal₀ : K ≃ₐ[L] K, gal₀ • (m^k • Q) =
       m^k • Q)
    (fw : complexBallApproximation K)
    (data : PhysicalRowCosts p v₀ k d m ιe θ D K₀ C₀ u T C τ U₀ v₁ σ₀ ζ label hi ho Q hf) :
    PhysicalSourceRows k d m ιe θ D K₀ C₀ u T C τ U₀ v₁ σ₀ ζ label hi ho Q hf := by
  unfold PhysicalSourceRows
  intro N β R J₀ target run
  letI : Finite (BoundedFrequency d m) := finitePhysicalFreq d m
  letI : Fintype (BoundedFrequency d m) := Fintype.ofFinite _
  refine data target ?_
  intro nz nb hζ hroot rows W Y₀ c old recv bad deleted hbad hC hcount hrow rowCost
    scale ℓ a a₁ hl hs hn hrank hK Rₛ Pₛ hside hm hd boxes
  have hR : 0 < R := zero_lt_one.trans_le hs
  obtain ⟨proj,rank,joint,_,arch⟩ := physicalJetCosts p v₀ fw hR.le rows rowCost
  have hbad' := (commonCorrBudget hR hbad rank (le_refl (2*c)) hC).1
  refine run hζ hroot rows proj bad deleted hbad' hcount hrow joint
    (fun w ψ => arch ψ w) ℓ a a₁ hl hs hn ?_ hK hside hm hd boxes
  have h : ((1-proj).rank : ℝ) * (⌊R⌋₊:ℝ)^31 ≤ (2*(c:ℝ)) * Fintype.card Y₀ := by
    rw [mul_comm (2*(c:ℝ))]
    exact le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hR.le) 31) (Nat.cast_nonneg _)) rank
  have h' : (1-proj).rank * ⌊R⌋₊^31 ≤ (2*c) * Fintype.card Y₀ := by exact_mod_cast h
  exact h'.trans (Nat.mul_le_mul_right _ hrank)

#print axioms physicalSourceOfCosts
end Q484.QuantTheta
