import Q484.SignedDirection.SpecialInitialCommon34
import Q484.SignedDirection.DirectionInjective

namespace Q484.Signed
open Module
open scoped Classical
theorem specialRescale35 {L W : Type*} [Field L] [AddCommGroup W] [Module L W]
    {x y w : W} {a : L} (ha : a ≠ 0) (h : x = a • y) :
    (∃ t : L, t ≠ 0 ∧ x = t • w) ↔ ∃ t : L, t ≠ 0 ∧ y = t • w := by
  constructor
  · rintro ⟨t,ht,eq⟩
    refine ⟨a⁻¹*t,mul_ne_zero (inv_ne_zero ha) ht,?_⟩
    rw [← smul_smul,← eq,h,inv_smul_smul₀ ha]
  · rintro ⟨t,ht,eq⟩
    exact ⟨a*t,mul_ne_zero ha ht,by rw [h,eq,mul_smul]⟩
end Q484.Signed

namespace Q484.Signed
open Q484.Mixed Module Matrix PowerSeries Q484.Height Q484.HeightGrid
open scoped Matrix Classical TensorProduct
variable (Wq : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ Wq.Point]
local notation "MW" => (ℚ ⊗[ℤ] Wq.Point)
local notation "tors" => (Nat.card (Submodule.torsion ℤ Wq.Point))
local notation "rkMW" => (finrank ℤ Wq.Point)
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

theorem specialInitialChange35
    {L : Type} {p : ℕ} [Fact p.Prime] [Field L] [CharZero L]
    (base : Basis (Fin (finrank ℤ Wq.Point)) ℤ (Wq.Point ⧸ Submodule.torsion ℤ Wq.Point))
    (points : Fin (finrank ℤ Wq.Point) → Wq.Point)
    (lifted : ∀ i, (Submodule.torsion ℤ Wq.Point).mkQ (points i) = base i)
    (incl : ℚ_[p] →ₐ[ℚ] L) (q : Wq.Point →+ ℚ_[p]) {height : Wq.Point → ℚ_[p]}
    {localHeight : Wq.Point → ℚ_[p]} (hhgt : BernardiNormalized localHeight height)
    (l : ℚ_[p]ˣ →* Multiplicative ℚ_[p])
    (sim : SimultaneousDirections82 Wq q incl hhgt base points lifted)
    (source : SpecialBasisTarget30 Wq base points lifted incl q hhgt l) :
  ∀ {W Sha : Type} (hp₂ : 2 < p) (ap : ℤ) (hap : (p : ℤ) ∣ ap)
    [AddCommGroup W] [Module L W] [Nonempty Sha] [IsAlgClosed L]
    (U₀ : Submodule ℚ MW) (hne₀ : U₀ ≠ ⊥)
    (d : L) (hd : d ≠ 0)
    (φ : ℤ_[p] →+* L) (hφ : Function.Injective φ) (series : ℕ → W) (Z : Fin 2 → PowerSeries L) (F : Module.End L W)
    (coord : W ≃ₗ[L] (Fin 2 → L))
    {I : Type} (bad : Finset I) (tam : I → ℕ) (hc : ∀ i ∈ bad, 0 < tam i)
    (fin : Finite Sha)
    (low : ∀ k < Fintype.card (Fin (finrank ℚ MW)), series k = 0)
    (g : PowerSeries ℤ_[p])
    (K : Type) [Field K] [CharZero K] [Algebra K L]
    {M D : Type} [AddCommGroup M] [AddCommGroup D]
    [Module (PowerSeries ℤ_[p]) M] [Module (PowerSeries ℤ_[p]) D]
    {T H : Type} [AddCommGroup T] [AddCommGroup H] [Module (PowerSeries ℤ_[p]) H]
    (globalMap : M →ₗ[PowerSeries ℤ_[p]] H)
    [IsLocalizedModule (Submonoid.powers (p : PowerSeries ℤ_[p])) globalMap]
    (positive : H) (loc : M →ₗ[PowerSeries ℤ_[p]] D) (ι : D →+ T)
    (rationalLoc : H →+ T) (commutes : ∀ x, ι (loc x) = rationalLoc (globalMap x))
    (regulator : T →+ (Fin 2 → PowerSeries L))
    (col : Fin 2 → D →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p])
    (rationalCol : Fin 2 → T →+ PowerSeries L)
    (compat : ∀ i x, rationalCol i (ι x) = PowerSeries.map φ (col i x))
    (B : Matrix (Fin 2) (Fin 2) (PowerSeries L))
    (hB : (B.map constantCoeff).det ≠ 0)
    {N : Type} [AddCommGroup N] [Module (PowerSeries ℤ_[p]) N]
    (lenG : HasElementaryCharacteristic N g)
    (reciprocity : ∀ j, acRootSeries (fun i => (signed_root_choice K L hp₂ hap i)⁻¹) (regulator (rationalLoc positive)) j =
      acRootSeries (fun i => (signed_root_choice K L hp₂ hap i)⁻¹) Z j)
    (decomp : ∀ j, acRootSeries (fun i => (signed_root_choice K L hp₂ hap i)⁻¹) Z j =
      rationalCol 0 (rationalLoc positive) * B 0 j + rationalCol 1 (rationalLoc positive) * B 1 j),
    ∃ (κ : M) (r : ℕ), globalMap κ = (p ^ r : ℕ) • positive ∧
      ι (loc κ) = (p ^ r : ℕ) • rationalLoc positive ∧
    ∀ (h : PowerSeries ℤ_[p])
    (lenH : HasElementaryCharacteristic (M ⧸ (PowerSeries ℤ_[p]) ∙ κ) h)
    (definitionPR : ∀ i,
      algebraMap (PowerSeries L) (FractionRing (PowerSeries L)) (directionVectorSeries coord series i) =
      algebraMap (PowerSeries L) (FractionRing (PowerSeries L))
        (regulator (ι (loc κ)) i * PowerSeries.map φ g) /
      algebraMap (PowerSeries L) (FractionRing (PowerSeries L)) (PowerSeries.map φ h)),
    acRootSeries (fun i => (signed_root_choice K L hp₂ hap i)⁻¹) (regulator (ι (loc κ))) =
      (fun i => PowerSeries.map φ (col i (loc κ))) ᵥ* B ∧
    regulator (rationalLoc positive) = Z ∧ ∃ A : Fin 2 → PowerSeries L,
      (∀ i, A i * PowerSeries.map φ h = regulator (ι (loc κ)) i * PowerSeries.map φ g) ∧
      (∀ V' : Fin 2 → PowerSeries L,
       (∀ i, V' i * PowerSeries.map φ h = regulator (ι (loc κ)) i * PowerSeries.map φ g) → V' = A) ∧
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
      ∃ u : ℤ_[p]ˣ, ∀ i : Fin 2,
        specialSignedCoord33 coord p ap (series (Fintype.card (Fin (finrank ℚ MW)))) i =
        (φ (u : ℤ_[p]) * bsdScalar Sha (∏ j ∈ bad, tam j) tors (incl (l (mordellGenerator p)).toAdd)
          (Fintype.card (Fin (finrank ℚ MW)))) *
          (signedMatrix (p : L) (ap : L) *ᵥ coord reg) i),
    ∃ n : ℕ, (∀ k < n, signedRowCoeff k Z = 0) ∧ signedRowCoeff n Z ≠ 0 ∧
      let w := correctDeRham coord p ap (signedRowCoeff n Z)
      coord (((1-F)^2 : Module.End L W) w) = signedRowCoeff n Z ∧
      (∃ t : L, t ≠ 0 ∧ w = t • reg) ∧
      (∀ R : Submodule ℚ MW → W,
        (∀ U : Submodule ℚ MW, regulatorPairing (mordellLog q incl) (mordellHeight hhgt incl)
          ω η pair (Module.finBasis ℚ U) (R U) 1) →
        ∀ U : Submodule ℚ MW, U ≠ ⊥ → ((∃ t : L, t ≠ 0 ∧ R U = t • w) ↔ U = ⊤)) ∧
      (∀ {ι : Type} [Fintype ι] [DecidableEq ι] {U : Submodule ℚ MW} (b : Basis ι ℚ U),
        U ≠ ⊥ → ∀ (x : W) (m : L), m ≠ 0 →
        regulatorPairing (mordellLog q incl) (mordellHeight hhgt incl) ω η pair b x m →
        ((∃ t : L, t ≠ 0 ∧ x = t • w) ↔ U = ⊤)) ∧
      ∃ R : Submodule ℚ MW → W,
        (∀ U : Submodule ℚ MW, regulatorPairing (mordellLog q incl) (mordellHeight hhgt incl)
          ω η pair (Module.finBasis ℚ U) (R U) 1) ∧
        w ≠ 0 ∧
        (∀ U V : Submodule ℚ MW, U ≠ ⊥ → V ≠ ⊥ → U ≠ V → LinearIndependent L ![R U,R V]) ∧
        (∀ U : Submodule ℚ MW, U ≠ ⊥ → U ≠ ⊤ → LinearIndependent L ![R U,w]) ∧
        ∃! U : Submodule ℚ MW, U ≠ ⊥ ∧ ∃ t : L, t ≠ 0 ∧ R U = t • w := by
  intro W Sha hp₂ ap hap _ _ _ _ U₀ hne₀ d hd φ hφ series Z F coord I bad tam hc fin
    low g K _ _ _ M D _ _ _ _ T H _ _ _ globalMap _ positive loc ι rationalLoc commutes
    regulator col rationalCol compat B hB N _ _ lenG reciprocity decomp
  have src := specialInitialCommon34 Wq base points lifted incl q hhgt l sim source
    (Sha:=Sha) hp₂ ap hap U₀ hne₀ d hd φ hφ series Z F coord bad tam hc fin
    low g K globalMap positive loc ι rationalLoc commutes regulator col rationalCol compat B hB lenG reciprocity decomp
  obtain ⟨κ,r,globalEq,locEq,advance⟩ := src
  refine ⟨κ,r,globalEq,locEq,?_⟩
  intro h lenH definitionPR
  obtain ⟨matrixEq,regEq,A,clearA,uniqueA,get⟩ := advance h lenH definitionPR
  refine ⟨matrixEq,regEq,A,clearA,uniqueA,?_⟩
  intro ω hω hF hrel η e heω heη pair pω pη pωη pηω reg ac
  obtain ⟨n,lowZ,nzZ,eq,prop,allR,existsR⟩ := get ω hω hF hrel η e heω heη pair pω pη pωη pηω ac
  refine ⟨n,lowZ,nzZ,eq,prop,allR,?_,existsR⟩
  intro ι' _ _ U b hu x m hm hx
  obtain ⟨R,hR,_⟩ := existsR
  have hs := mordellHeight_symm hhgt incl
  obtain ⟨s,hs₀,sx⟩ := rawPR_coordinates _ _ ω η pair b hs e heω heη d hd pω pη pωη pηω
    hu x m hm (regulatorPairing.raw _ _ ω η pair hs b x m hx)
  obtain ⟨t,ht₀,ty⟩ := rawPR_coordinates _ _ ω η pair (Module.finBasis ℚ U) hs e heω heη d hd pω pη pωη pηω
    hu (R U) 1 one_ne_zero (regulatorPairing.raw _ _ ω η pair hs _ _ _ (hR U))
  obtain ⟨a,ha,nz,scale⟩ := direction_change_coordinates (mordellLog q incl) (mordellHeight hhgt incl)
    b (Module.finBasis ℚ U) e x (R U) s t hs₀ ht₀ sx ty
  exact (specialRescale35 nz scale).trans (allR R hR U hu)

#print axioms specialInitialChange35
end Q484.Signed
