import Q484.SignedDirection.DirectionVectorSeries
import Q484.SignedDirection.DirectionLocalKato
import Q484.SignedDirection.DirectionCharacteristicNormalize
namespace Q484.Signed
open Q484.Mixed Module Matrix PowerSeries Q484.Height Q484.HeightGrid
open scoped Matrix Classical TensorProduct
variable (Wq : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ Wq.Point]
local notation "MW" => (ℚ ⊗[ℤ] Wq.Point)
local notation "tors" => (Nat.card (Submodule.torsion ℤ Wq.Point))
local notation "rkMW" => (finrank ℤ Wq.Point)
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

theorem specialActualNormalize
    {L : Type} {p : ℕ} [Fact p.Prime] [Field L] [CharZero L]
    (base : Basis (Fin (finrank ℤ Wq.Point)) ℤ (Wq.Point ⧸ Submodule.torsion ℤ Wq.Point))
    (points : Fin (finrank ℤ Wq.Point) → Wq.Point)
    (lifted : ∀ i, (Submodule.torsion ℤ Wq.Point).mkQ (points i) = base i)
    (incl : ℚ_[p] →ₐ[ℚ] L) (q : Wq.Point →+ ℚ_[p]) {height : Wq.Point → ℚ_[p]}
    {localHeight : Wq.Point → ℚ_[p]} (hhgt : BernardiNormalized localHeight height)
    (hi : AlgebraicIndependent ℚ (directionEntries (mordellLog q incl) (mordellHeight hhgt incl)
      (mordellHeight_symm hhgt incl) (mordell_basis Wq.Point base points lifted).choose)) :
  ∀ {W Sha : Type} (hp₂ : 2 < p) (ap : ℤ) (hap : (p : ℤ) ∣ ap)
    [AddCommGroup W] [Module L W] [Nonempty Sha] [IsAlgClosed L]
    (l : ℚ_[p]ˣ →* Multiplicative ℚ_[p]) (hl : NormalizedLog p (RingHom.id ℚ_[p]) l)
    (hrank : 0 < rkMW)
    (d : L) (hd : d ≠ 0)
    (φ : ℤ_[p] →+* L) (hφ : Function.Injective φ) (series : ℕ → W) (Z : Fin 2 → PowerSeries L) (F : Module.End L W)
    (coord : W ≃ₗ[L] (Fin 2 → L))
    {I : Type} (bad : Finset I) (tam : I → ℕ) (hc : ∀ i ∈ bad, 0 < tam i)
    (fin : Finite Sha)
    (low : ∀ k < Fintype.card (Fin (finrank ℚ MW)), series k = 0)
    (r : ℕ) (h g : PowerSeries ℤ_[p])
    (K : Type) [Field K] [CharZero K] [Algebra K L]
    {M D : Type} [AddCommGroup M] [AddCommGroup D]
    [Module (PowerSeries ℤ_[p]) M] (κ : M)
    (lenH : HasElementaryCharacteristic (M ⧸ (PowerSeries ℤ_[p]) ∙ κ) h)
    (loc : M →+ D) (z : D)
    (clear : loc κ = (p ^ r : ℕ) • z)
    (regulator : D →+ (Fin 2 → PowerSeries L))
    {N : Type} [AddCommGroup N] [Module (PowerSeries ℤ_[p]) N]
    (h₀ g₀ : PowerSeries ℤ_[p])
    (lenH₀ : HasElementaryCharacteristic (M ⧸ (PowerSeries ℤ_[p]) ∙ κ) h₀)
    (lenG : HasElementaryCharacteristic N g)
    (lenG₀ : HasElementaryCharacteristic N g₀)
    (convolution : ∀ n : ℕ,
      (∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, PowerSeries.coeff x.2 (PowerSeries.map φ h₀) • series x.1) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, PowerSeries.coeff x.2 (PowerSeries.map φ g₀) •
        coord.symm (signedRowCoeff x.1 (regulator (loc κ))))
    (reciprocity : ∀ j, acRootSeries (fun i => (signed_root_choice K L hp₂ hap i)⁻¹) (regulator z) j =
      acRootSeries (fun i => (signed_root_choice K L hp₂ hap i)⁻¹) Z j)
    , ∃ A : Fin 2 → PowerSeries L,
      (∀ i, A i * PowerSeries.map φ h = regulator (loc κ) i * PowerSeries.map φ g) ∧
      (∀ V' : Fin 2 → PowerSeries L,
       (∀ i, V' i * PowerSeries.map φ h = regulator (loc κ) i * PowerSeries.map φ g) → V' = A) ∧
    ∀ (ω : W)
    (hω : coord ω = ![1,0]) (hF : coord (F ω) = ![0,1])
    (hrel : F (F ω) = ((ap : L)/(p : L)) • F ω - (1/(p : L)) • ω)
    (η : W) (e : W ≃ₗ[L] (Fin 2 → L)) (heω : e ω = ![1,0]) (heη : e η = ![0,1])
    (pair : W →ₗ[L] W →ₗ[L] L) (pω : pair ω ω = 0) (pη : pair η η = 0)
    (pωη : pair ω η = d) (pηω : pair η ω = -d)
    , let reg := (regulatorPairing_exists (mordellLog q incl) (mordellHeight hhgt incl)
        ω η pair d hd pω pη pωη pηω ((mordell_basis Wq.Point base points lifted).choose.map (Submodule.topEquiv).symm)
        ((Submodule.span ℤ (Set.range points)).toAddSubgroup.index : L)).choose
    ∀
    (ac : ∀ (n₀ : ℕ) (C₀ : Matrix (Fin (finrank ℚ MW)) (Fin n₀) L) , (Function.Injective C₀.mulVec)
    → (∀ x, (fun i => (mordellLog q incl) ((mordell_basis Wq.Point base points lifted).choose i)) ⬝ᵥ x = 0 ↔ ∃ y, C₀ *ᵥ y = x)
      → Finite Sha →
      (C₀ᵀ * ((-2/d) • (Matrix.of fun i j => (mordellHeight hhgt incl) ((mordell_basis Wq.Point base points lifted).choose i) ((mordell_basis Wq.Point base points lifted).choose j))) * C₀).det ≠ 0 →
      ∃ u : ℤ_[p]ˣ, series (Fintype.card (Fin (finrank ℚ MW))) =
        ((φ (u : ℤ_[p]) * bsdScalar Sha (∏ i ∈ bad, tam i) tors (incl (l (mordellGenerator p)).toAdd) (Fintype.card (Fin (finrank ℚ MW)))) •
          (((1-F)^2 : Module.End L W) reg))),
    ∃ n : ℕ, (∀ k < n, signedRowCoeff k Z = 0) ∧ signedRowCoeff n Z ≠ 0 ∧
      let w := correctDeRham coord p ap (signedRowCoeff n Z)
      coord (((1-F)^2 : Module.End L W) w) = signedRowCoeff n Z ∧
      (∃ t : L, t ≠ 0 ∧ w = t • reg) ∧
      ∃ R : Submodule ℚ MW → W,
        (∀ U : Submodule ℚ MW, regulatorPairing (mordellLog q incl) (mordellHeight hhgt incl)
          ω η pair (Module.finBasis ℚ U) (R U) 1) ∧
        (∀ U : Submodule ℚ MW, U ≠ ⊥ → R U ≠ 0) ∧
        (∀ U V : Submodule ℚ MW, U ≠ ⊥ → V ≠ ⊥ →
          ((∃ t : L, t ≠ 0 ∧ R U = t • R V) ↔ U = V)) ∧
        ∀ U : Submodule ℚ MW, U ≠ ⊥ → ((∃ t : L, t ≠ 0 ∧ R U = t • w) ↔ U = ⊤) := by
  intro W Sha hp₂ ap hap _ _ _ _ l hl hrank d hd φ hφ series Z F coord I bad tam hc fin
    low r h g K _ _ _ M D _ _ _ κ lenH loc z clear regulator N _ _ h₀ g₀ lenH₀ lenG lenG₀
    convolution reciprocity
  have arithmetic := directionVectorArithmetic coord series (regulator (loc κ))
    (PowerSeries.map φ h₀) (PowerSeries.map φ g₀) convolution
  have lowV : ∀ k < Fintype.card (Fin (finrank ℚ MW)),
      signedRowCoeff k (directionVectorSeries coord series) = 0 := by
    intro k hk
    rw [directionVectorCoeff, low k hk, map_zero]
  obtain ⟨A,ha,hlo,lead⟩ := directionCharacteristicNormalize φ κ lenH lenH₀ lenG lenG₀
    (directionVectorSeries coord series) (regulator (loc κ)) arithmetic _ lowV
  have main := directionLocalKato Wq base points lifted incl q hhgt hi (Sha := Sha)
    hp₂ ap hap l hl hrank d hd φ hφ A Z F coord bad tam hc fin hlo r h g K κ lenH
    loc z clear regulator ha reciprocity
  refine ⟨A,ha,main.1,?_⟩
  intro ω hω hF hrel η e heω heη pair pω pη pωη pηω
  dsimp only
  intro ac
  apply main.2 ω hω hF hrel η e heω heη pair pω pη pωη pηω
  intro n₀ C₀ inj ker fs det
  simp only [map_smul, mul_smul]
  apply lead
  obtain ⟨u,hu⟩ := ac n₀ C₀ inj ker fs det
  exact ⟨u, by simp only [directionVectorCoeff, hu, map_smul, mul_smul]⟩

#print axioms specialActualNormalize
end Q484.Signed

