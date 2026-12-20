import Q484.SignedFull.KatoStrictRoot38
import Q484.SignedFull.KatoInitialCross39
import Q484.SignedOrders.FractionNonzero
import Q484.SignedFull.KatoActualGenerators37
import Q484.SignedFull.KatoStrictPT32
import Q484.SignedFull.KatoStrictTorsion32
namespace Q484.Signed
open Q484.Mixed Module Matrix PowerSeries Q484.Height Q484.HeightGrid
open scoped Matrix Classical TensorProduct
attribute [local instance] lambdaNormalization
variable (Wq : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ Wq.Point]
local notation "MW" => (ℚ ⊗[ℤ] Wq.Point)
local notation "tors" => (Nat.card (Submodule.torsion ℤ Wq.Point))
local notation "rkMW" => (finrank ℤ Wq.Point)
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

def katoStrictCrossResult40 (p : ℕ) [Fact p.Prime] {D₀ U₀ : Type}
    [AddCommGroup D₀] [AddCommGroup U₀]
    (R : D₀ →+ U₀) (C : U₀ →+ D₀) (A : (ZMod p)ˣ → U₀ →+ U₀) : Prop :=
    ∀ {H U : Type} [AddCommGroup H] [AddCommGroup U]
    [Module ℤ_[p] D₀] [Module ℤ_[p] U₀] [Module ℤ_[p] H] [Module ℤ_[p] U]
    [Module ℚ_[p] H] [Module ℚ_[p] U]
    [Module (PowerSeries ℤ_[p]) D₀] [Module (PowerSeries ℤ_[p]) U₀]
    [Module (PowerSeries ℤ_[p]) H] [Module (PowerSeries ℤ_[p]) U]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) D₀]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) U₀]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) H]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) U]
    [IsScalarTower ℤ_[p] ℚ_[p] H] [IsScalarTower ℤ_[p] ℚ_[p] U]
    (globalMap : D₀ →ₗ[PowerSeries ℤ_[p]] H) (up : U₀ →ₗ[PowerSeries ℤ_[p]] U)
    [IsLocalizedModule (Submonoid.powers (p : PowerSeries ℤ_[p])) globalMap]
    [IsLocalizedModule (Submonoid.powers (p : PowerSeries ℤ_[p])) up],
    ∃ (act : (ZMod p)ˣ →* (U ≃ₗ[ℚ_[p]] U)) (res : H →ₗ[ℚ_[p]] U) (cor : U →ₗ[ℚ_[p]] H),
      (∀ b, res (globalMap b) = up (R b)) ∧ (∀ b, cor (up b) = globalMap (C b)) ∧
      (∀ x b, act x (up b) = up (A x b)) ∧
      (∀ y, res (cor y) = ∑ x : (ZMod p)ˣ, act x y) ∧
      (∀ y, cor (res y) = (Fintype.card (ZMod p)ˣ : ℚ_[p]) • y) ∧
      ∀     {L : Type}  [Field L] [CharZero L]
    (base : Basis (Fin (finrank ℤ Wq.Point)) ℤ (Wq.Point ⧸ Submodule.torsion ℤ Wq.Point))
    (points : Fin (finrank ℤ Wq.Point) → Wq.Point)
    (lifted : ∀ i, (Submodule.torsion ℤ Wq.Point).mkQ (points i) = base i)
    (incl : ℚ_[p] →ₐ[ℚ] L) (q : Wq.Point →+ ℚ_[p]) {height : Wq.Point → ℚ_[p]}
    {localHeight : Wq.Point → ℚ_[p]} (hhgt : BernardiNormalized localHeight height)
    (l : ℚ_[p]ˣ →* Multiplicative ℚ_[p]) (shared : SpecialShared82 Wq base points lifted incl q hhgt l),
  ∀ {W Sha : Type} (hp₂ : 2 < p) (ap : ℤ) (hap : (p : ℤ) ∣ ap)
    [AddCommGroup W] [Module L W] [Nonempty Sha] [IsAlgClosed L]
    (hrank : 0 < rkMW)
    (d : L) (hd : d ≠ 0)
    (φ : ℤ_[p] →+* L) (hφ : Function.Injective φ) (series : ℕ → W) (Z : Fin 2 → PowerSeries L) (F : Module.End L W)
    (coord : W ≃ₗ[L] (Fin 2 → L))
    {I : Type} (bad : Finset I) (tam : I → ℕ) (hc : ∀ i ∈ bad, 0 < tam i)
    (fin : Finite Sha)
    (low : ∀ k < Fintype.card (Fin (finrank ℚ MW)), series k = 0)
    (g : PowerSeries ℤ_[p])
    (K : Type) [Field K] [CharZero K] [Algebra K L]
    {D : Type} [AddCommGroup D]
    [Module (PowerSeries ℤ_[p]) D] {T : Type} [AddCommGroup T]
    (upstairs : U) (loc : D₀ →ₗ[PowerSeries ℤ_[p]] D) (ι : D →+ T)
    (rationalLoc : H →+ T) (commutes : ∀ x, ι (loc x) = rationalLoc (globalMap x))
    (regulator : T →+ (Fin 2 → PowerSeries L))
    (col : Fin 2 → D →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p])
    (rationalCol : Fin 2 → T →+ PowerSeries L)
    (compat : ∀ i x, rationalCol i (ι x) = PowerSeries.map φ (col i x))
    (B : Matrix (Fin 2) (Fin 2) (PowerSeries L))
    (hB : (B.map constantCoeff).det ≠ 0)
    {N₁ M₁ H₁ : Type} [Group N₁] [TopologicalSpace N₁] [AddCommGroup M₁]
    [DistribMulAction N₁ M₁] [TopologicalSpace M₁] [IsTopologicalAddGroup M₁]
    [AddCommGroup H₁] (away : AddSubgroup (N₁ → M₁)) (locInf : (N₁ → M₁) → H₁)
    (hloc : ∀ a b, a ∈ signedCocycles N₁ M₁ → b ∈ signedCocycles N₁ M₁ →
      locInf (a + b) = locInf a + locInf b)
    [Module (PowerSeries ℤ_[p]) (KummerChar (selmerStrictGroup away locInf hloc))]
    (lenG : HasElementaryCharacteristic (KummerChar (selmerStrictGroup away locInf hloc)) g)
    , let positive := ((↑(p - 1) : ℚ_[p])⁻¹) • cor upstairs
    let projected := ((↑(p - 1) : ℚ_[p])⁻¹) • ∑ σ : (ZMod p)ˣ, act σ upstairs
    ∀ (reciprocity : ∀ j, acRootSeries (fun i => (signed_root_choice K L hp₂ hap i)⁻¹) (regulator (rationalLoc positive)) j =
      acRootSeries (fun i => (signed_root_choice K L hp₂ hap i)⁻¹) Z j)
    (decomp : ∀ j, acRootSeries (fun i => (signed_root_choice K L hp₂ hap i)⁻¹) Z j =
      rationalCol 0 (rationalLoc positive) * B 0 j + rationalCol 1 (rationalLoc positive) * B 1 j),
    res positive = projected ∧ (∀ σ : (ZMod p)ˣ, act σ projected = projected) ∧
    ((↑(p - 1) : ℚ_[p])⁻¹) • cor projected = positive ∧
    ∃ (κ : D₀) (r : ℕ), globalMap κ = (p ^ r : ℕ) • positive ∧
      ι (loc κ) = (p ^ r : ℕ) • rationalLoc positive ∧
    ∀ (h : PowerSeries ℤ_[p])
    (lenH : HasElementaryCharacteristic (D₀ ⧸ (PowerSeries ℤ_[p]) ∙ κ) h)
,
    (∀ (definitionPR : ∀ i,
      algebraMap (PowerSeries L) (FractionRing (PowerSeries L)) (directionVectorSeries coord series i) =
      algebraMap (PowerSeries L) (FractionRing (PowerSeries L))
        (regulator (ι (loc κ)) i * PowerSeries.map φ g) /
      algebraMap (PowerSeries L) (FractionRing (PowerSeries L)) (PowerSeries.map φ h)),
    let Y := directionVectorSeries coord series
    let ρ := fun j => (signed_root_choice K L hp₂ hap j)⁻¹
    ∀ (m : ℕ) (vanish : ∀ k < m, signedRowCoeff k Y = 0) (lead : signedRowCoeff m Y ≠ 0)
      (sep : ∀ i, (signedRowCoeff m Y 0 + ρ 0 * signedRowCoeff m Y 1) * constantCoeff (B i 1) ≠
        (signedRowCoeff m Y 0 + ρ 1 * signedRowCoeff m Y 1) * constantCoeff (B i 0)),
      (∀ i, ∃ x, col i (loc x) ≠ 0) ∧
      (∀ i, col i (loc κ) ≠ 0 ∧ rationalCol i (rationalLoc positive) ≠ 0) ∧
    ∀ (tate : D →+ H₁ →+ AddCircle (1 : ℚ)) (hz : ∀ m, locInf (signedCoboundary N₁ M₁ m) = 0)
    (perfect : Function.Surjective tate) 
    , let S := selmerStrictGroup away locInf hloc
    let B := fun j => selmerSignedGroup away locInf tate (col j) hloc
    let inc := fun j => selmerStrictInclusion away locInf hloc tate (col j)
    let locPT := fun j => selmerStrictLoc away locInf hloc tate (col j) hz
    ∀ [∀ j, Module (PowerSeries ℤ_[p]) (KummerChar (B j))]
      (hsmul : ∀ j (r : PowerSeries ℤ_[p]) (χ : KummerChar (B j)) (x : S),
        (r • χ) (inc j x) = (r • kummerPull (inc j) χ) x)
      (lin : ∀ j (r : PowerSeries ℤ_[p]) (v : D),
        kummerPull (locPT j) (tate (r • v)) = r • kummerPull (locPT j) (tate v))
      [Module.IsTorsionFree (PowerSeries ℤ_[p]) D₀]
      (rank : Module.rank (PowerSeries ℤ_[p]) D₀ = 1)
      (surj : ∀ i, Function.Surjective (col i))
      (sprung : ∀ i, rationalCol i (rationalLoc positive) ≠ 0 → ∀ x,
        (∀ b, tate x (locPT i b) = 0) ↔ ∃ m, col i (loc m) = col i x),
      ∃ ξ : Fin 2 → PowerSeries ℤ_[p], ∀ i, IsLocalCharacteristic (KummerChar (B i)) (ξ i) ∧
        col i (loc κ) * g = ξ i * h ∧
        ∀ t, IsLocalCharacteristic (KummerChar (B i)) t →
          Associated (col i (loc κ) * g) (t * h)) ∧
    ∀ (definitionPR : ∀ i,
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
      ∃ u : ℤ_[p]ˣ, series (Fintype.card (Fin (finrank ℚ MW))) =
        ((φ (u : ℤ_[p]) * bsdScalar Sha (∏ i ∈ bad, tam i) tors (incl (l (mordellGenerator p)).toAdd) (Fintype.card (Fin (finrank ℚ MW)))) •
          (((1-F)^2 : Module.End L W) reg))),
    ∃ n : ℕ, (∀ k < n, signedRowCoeff k Z = 0) ∧ signedRowCoeff n Z ≠ 0 ∧
      let w := correctDeRham coord p ap (signedRowCoeff n Z)
      coord (((1-F)^2 : Module.End L W) w) = signedRowCoeff n Z ∧
      (∃ t : L, t ≠ 0 ∧ w = t • reg) ∧
      ∀ R : Submodule ℚ MW → W,
        (∀ U : Submodule ℚ MW, regulatorPairing (mordellLog q incl) (mordellHeight hhgt incl)
          ω η pair (Module.finBasis ℚ U) (R U) 1) →
        ∀ U : Submodule ℚ MW, U ≠ ⊥ → ((∃ t : L, t ≠ 0 ∧ R U = t • w) ↔ U = ⊤)

theorem katoStrictCross40 (p : ℕ) [Fact p.Prime] {D₀ U₀ : Type}
    [AddCommGroup D₀] [AddCommGroup U₀]
    (R : D₀ →+ U₀) (C : U₀ →+ D₀) (A : (ZMod p)ˣ → U₀ →+ U₀)
    (signs : katoStrictPTResult32 Wq p R C A) : katoStrictCrossResult40 Wq p R C A := by
  intro H U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ globalMap up _ _
  obtain ⟨act,res,cor,hr,hc₁,ha,trace,degree,run⟩ := signs globalMap up
  refine ⟨act,res,cor,hr,hc₁,ha,trace,degree,?_⟩
  intro L _ _ base points lifted incl q height localHeight hhgt l shared
    W Sha hp₂ ap hap _ _ _ _ hrank d hd φ hφ series Z F coord I bad tam hc fin
    low g K _ _ _ D _ _ T _ upstairs loc ι rationalLoc commutes regulator col rationalCol compat B hB
    N₁ M₁ H₁ _ _ _ _ _ _ _ away locInf hloc _ lenG positive projected reciprocity decomp
  obtain ⟨hres,hinv,hcor,κ,r,hκ,clear,rest⟩ := run (L := L) base points lifted incl q hhgt l shared
    (Sha := Sha) hp₂ ap hap hrank d hd φ hφ series Z F coord bad tam hc fin low g K
    upstairs loc ι rationalLoc commutes regulator col rationalCol compat B hB away locInf hloc lenG reciprocity decomp
  refine ⟨hres,hinv,hcor,κ,r,hκ,clear,?_⟩
  intro h lenH
  refine ⟨?_,(rest h lenH).2⟩
  intro definitionPR Y ρ m vanish lead sep
  have hh := lenH.map_ne_zero hφ
  have hzreg := ((rest h lenH).2 definitionPR).2.1
  have fraction (i : Fin 2) : Y i * PowerSeries.map φ h =
      Z i * (((p ^ r : ℕ) : PowerSeries L) * PowerSeries.map φ g) := by
    have e : Y i * PowerSeries.map φ h = regulator (ι (loc κ)) i * PowerSeries.map φ g := by
      apply IsFractionRing.injective (PowerSeries L) (FractionRing (PowerSeries L))
      rw [map_mul]
      exact (eq_div_iff ((map_ne_zero_iff (algebraMap (PowerSeries L) (FractionRing (PowerSeries L)))
        (IsFractionRing.injective _ _)).mpr hh)).mp (definitionPR i)
    rw [e, clear, map_nsmul, hzreg, Pi.smul_apply, nsmul_eq_mul]
    ring
  have cross := katoArithmeticCross39 ρ Y Z B hh fraction m vanish lead sep
  have image := katoRootImage37 loc col ι rationalCol φ compat (rationalLoc positive)
    ⟨κ,r,clear⟩ (acRootSeries ρ Z) B decomp cross
  have common := katoCommonNonzero35 loc col ι rationalCol φ hφ compat clear lenH image
  refine ⟨image, common, ?_⟩
  intro tate hz perfect S B₁ inc locPT _ hsmul lin _ rank surj sprung
  exact katoActualGenerators37 away locInf hloc tate col hz perfect loc hsmul lin rank κ surj
    φ ι (rationalLoc positive) r clear rationalCol compat (fun i => (common i).2) sprung lenH lenG

#print axioms katoStrictCross40
end Q484.Signed

