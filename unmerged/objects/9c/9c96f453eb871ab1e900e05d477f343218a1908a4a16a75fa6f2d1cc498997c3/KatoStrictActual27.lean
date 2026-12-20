import Q484.SignedFull.KatoSignPT23
namespace Q484.Signed
open Q484.Mixed Module Matrix PowerSeries Q484.Height Q484.HeightGrid
open scoped Matrix Classical TensorProduct
variable (Wq : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ Wq.Point]
local notation "MW" => (ℚ ⊗[ℤ] Wq.Point)
local notation "tors" => (Nat.card (Submodule.torsion ℤ Wq.Point))
local notation "rkMW" => (finrank ℤ Wq.Point)
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

theorem katoStrictActual27
    {L : Type} {p : ℕ} [Fact p.Prime] [Field L] [CharZero L]
    (base : Basis (Fin (finrank ℤ Wq.Point)) ℤ (Wq.Point ⧸ Submodule.torsion ℤ Wq.Point))
    (points : Fin (finrank ℤ Wq.Point) → Wq.Point)
    (lifted : ∀ i, (Submodule.torsion ℤ Wq.Point).mkQ (points i) = base i)
    (incl : ℚ_[p] →ₐ[ℚ] L) (q : Wq.Point →+ ℚ_[p]) {height : Wq.Point → ℚ_[p]}
    {localHeight : Wq.Point → ℚ_[p]} (hhgt : BernardiNormalized localHeight height)
    (l : ℚ_[p]ˣ →* Multiplicative ℚ_[p]) (shared : SpecialShared82 Wq base points lifted incl q hhgt l) :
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
    {M D : Type} [AddCommGroup M] [AddCommGroup D]
    [Module (PowerSeries ℤ_[p]) M] [Module (PowerSeries ℤ_[p]) D]
    {T H : Type} [AddCommGroup T] [AddCommGroup H] [Module (PowerSeries ℤ_[p]) H]
    (globalMap : M →ₗ[PowerSeries ℤ_[p]] H)
    [IsLocalizedModule (Submonoid.powers (p : PowerSeries ℤ_[p])) globalMap]
    {U Δ : Type} [AddCommGroup U] [Group Δ] [Fintype Δ] [Module ℚ_[p] H] [Module ℚ_[p] U]
    (order : Fintype.card Δ = p - 1)
    (act : Δ →* (U ≃ₗ[ℚ_[p]] U))
    (res : H →ₗ[ℚ_[p]] U) (cor : U →ₗ[ℚ_[p]] H)
    (trace : ∀ x, res (cor x) = ∑ σ : Δ, act σ x)
    (degree : ∀ x, cor (res x) = (Fintype.card Δ : ℚ_[p]) • x)
    (upstairs : U) (loc : M →ₗ[PowerSeries ℤ_[p]] D) (ι : D →+ T)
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
    let projected := ((↑(p - 1) : ℚ_[p])⁻¹) • ∑ σ : Δ, act σ upstairs
    ∀ (reciprocity : ∀ j, acRootSeries (fun i => (signed_root_choice K L hp₂ hap i)⁻¹) (regulator (rationalLoc positive)) j =
      acRootSeries (fun i => (signed_root_choice K L hp₂ hap i)⁻¹) Z j)
    (decomp : ∀ j, acRootSeries (fun i => (signed_root_choice K L hp₂ hap i)⁻¹) Z j =
      rationalCol 0 (rationalLoc positive) * B 0 j + rationalCol 1 (rationalLoc positive) * B 1 j),
    res positive = projected ∧ (∀ σ : Δ, act σ projected = projected) ∧
    ((↑(p - 1) : ℚ_[p])⁻¹) • cor projected = positive ∧
    ∃ (κ : M) (r : ℕ), globalMap κ = (p ^ r : ℕ) • positive ∧
      ι (loc κ) = (p ^ r : ℕ) • rationalLoc positive ∧
    ∀ (h : PowerSeries ℤ_[p])
    (lenH : HasElementaryCharacteristic (M ⧸ (PowerSeries ℤ_[p]) ∙ κ) h)
,
    (∀ (tate : D →+ H₁ →+ AddCircle (1 : ℚ)) (hz : ∀ m, locInf (signedCoboundary N₁ M₁ m) = 0)
    (perfect : Function.Surjective tate) 
    , let S := selmerStrictGroup away locInf hloc
    let B := fun j => selmerSignedGroup away locInf tate (col j) hloc
    let inc := fun j => selmerStrictInclusion away locInf hloc tate (col j)
    let locPT := fun j => selmerStrictLoc away locInf hloc tate (col j) hz
    ∀
      [∀ j, Module (PowerSeries ℤ_[p]) (KummerChar (B j))]
      (hsmul : ∀ j (r : PowerSeries ℤ_[p]) (χ : KummerChar (B j)) (x : S),
        (r • χ) (inc j x) = (r • kummerPull (inc j) χ) x)
      (lin : ∀ j (r : PowerSeries ℤ_[p]) (v : D),
        kummerPull (locPT j) (tate (r • v)) = r • kummerPull (locPT j) (tate v))
      [Module.IsTorsionFree (PowerSeries ℤ_[p]) M]
      (rank : Module.rank (PowerSeries ℤ_[p]) M = 1)
      (surj : ∀ i, Function.Surjective (col i)) (nonzero : ∀ i, rationalCol i (rationalLoc positive) ≠ 0)
      (sprung : ∀ i, rationalCol i (rationalLoc positive) ≠ 0 → ∀ x,
        (∀ b, tate x (locPT i b) = 0) ↔ ∃ m, col i (loc m) = col i x)
      (htor : Module.IsTorsion (PowerSeries ℤ_[p]) (KummerChar S))
      {ξ : Fin 2 → PowerSeries ℤ_[p]}
      (hx : ∀ i, Module.IsTorsion (PowerSeries ℤ_[p]) (KummerChar (B i)) →
        HasElementaryCharacteristic (KummerChar (B i)) (ξ i)),
      ∀ i, Associated (col i (loc κ) * g) (ξ i * h)) ∧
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
        ∀ U : Submodule ℚ MW, U ≠ ⊥ → ((∃ t : L, t ≠ 0 ∧ R U = t • w) ↔ U = ⊤) := by
  classical
  intro W Sha hp₂ ap hap _ _ _ _ hrank d hd φ hφ series Z F coord I bad tam hc fin low g K _ _ _
    M D _ _ _ _ T H _ _ _ globalMap _ U Δ _ _ _ _ _ order act res cor trace degree
    upstairs loc ι rationalLoc commutes regulator col rationalCol compat B hB
    N₁ M₁ H₁ _ _ _ _ _ _ _ away locInf hloc _ lenG positive projected reciprocity decomp
  have j := katoSignPT23 Wq base points lifted incl q hhgt l shared (Sha := Sha) hp₂ ap hap
    hrank d hd φ hφ series Z F coord bad tam hc fin low g K globalMap order
    act res cor trace degree upstairs loc ι rationalLoc commutes regulator col rationalCol
    compat B hB lenG reciprocity decomp
  refine ⟨j.1,j.2.1,j.2.2.1,?_⟩
  obtain ⟨κ,r,hκ,hclear,rest⟩ := j.2.2.2
  refine ⟨κ,r,hκ,hclear,?_⟩
  intro h₀ lenH
  refine ⟨?_,(rest h₀ lenH).2⟩
  intro tate hz perfect S B₁ inc locPT _ hsmul lin _ rank surj nonzero sprung htor ξ hx
  exact (rest h₀ lenH).1 away locInf hloc tate hz perfect hsmul lin rank surj
    nonzero sprung htor lenG hx

#print axioms katoStrictActual27
end Q484.Signed
