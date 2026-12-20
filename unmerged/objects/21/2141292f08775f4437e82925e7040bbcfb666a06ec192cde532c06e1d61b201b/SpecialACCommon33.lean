import Q484.SignedDirection.SpecialACVector32
namespace Q484.Signed
open Q484.Mixed Module Matrix PowerSeries Q484.Height Q484.HeightGrid
open scoped Matrix Classical TensorProduct
variable (Wq : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ Wq.Point]
local notation "MW" => (ℚ ⊗[ℤ] Wq.Point)
local notation "tors" => (Nat.card (Submodule.torsion ℤ Wq.Point))
local notation "rkMW" => (finrank ℤ Wq.Point)
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

noncomputable def specialSignedCoord33 {L W : Type} [Field L]
    [AddCommGroup W] [Module L W] (coord : W ≃ₗ[L] (Fin 2 → L)) (p a : L) (x : W) : Fin 2 → L :=
  ![(p-a^2)*coord x 0-a*coord x 1, -a*coord x 0-coord x 1]

theorem specialSignedExpand33 {L W : Type} [Field L] [AddCommGroup W] [Module L W]
    (coord : W ≃ₗ[L] (Fin 2 → L)) (p a : L) (hp : p ≠ 0) (F : Module.End L W) (ω : W)
    (hω : coord ω = ![1,0]) (hF : coord (F ω) = ![0,1])
    (hrel : F (F ω) = (a/p) • F ω - (1/p) • ω) (x : W) :
    x = specialSignedCoord33 coord p a x 0 • (-F (F ω)) +
      specialSignedCoord33 coord p a x 1 • (p • F (F (F ω))) := by
  have cube : F (F (F ω)) = (a/p) • F (F ω) - (1/p) • F ω := by
    exact (congrArg F hrel).trans (by rw [map_sub,map_smul,map_smul])
  apply coord.injective
  rw [cube,hrel]
  simp only [map_add,map_smul,map_neg,map_sub,hω,hF]
  ext i
  fin_cases i <;> simp [specialSignedCoord33] <;> field_simp <;> ring

theorem specialACCommon33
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
    (r : ℕ) (h g : PowerSeries ℤ_[p])
    (K : Type) [Field K] [CharZero K] [Algebra K L]
    {M D : Type} [AddCommGroup M] [AddCommGroup D]
    [Module (PowerSeries ℤ_[p]) M] (κ : M)
    (lenH : HasElementaryCharacteristic (M ⧸ (PowerSeries ℤ_[p]) ∙ κ) h)
    [Module (PowerSeries ℤ_[p]) D] {T : Type} [AddCommGroup T]
    (loc : M →ₗ[PowerSeries ℤ_[p]] D) (ι : D →+ T) (z : T)
    (clear : ι (loc κ) = (p ^ r : ℕ) • z)
    (regulator : T →+ (Fin 2 → PowerSeries L))
    (col : Fin 2 → D →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p])
    (rationalCol : Fin 2 → T →+ PowerSeries L)
    (compat : ∀ i x, rationalCol i (ι x) = PowerSeries.map φ (col i x))
    (B : Matrix (Fin 2) (Fin 2) (PowerSeries L))
    (hB : (B.map constantCoeff).det ≠ 0)
    {N : Type} [AddCommGroup N] [Module (PowerSeries ℤ_[p]) N]
    (lenG : HasElementaryCharacteristic N g)
    (definitionPR : ∀ i,
      algebraMap (PowerSeries L) (FractionRing (PowerSeries L)) (directionVectorSeries coord series i) =
      algebraMap (PowerSeries L) (FractionRing (PowerSeries L))
        (regulator (ι (loc κ)) i * PowerSeries.map φ g) /
      algebraMap (PowerSeries L) (FractionRing (PowerSeries L)) (PowerSeries.map φ h))
    (reciprocity : ∀ j, acRootSeries (fun i => (signed_root_choice K L hp₂ hap i)⁻¹) (regulator z) j =
      acRootSeries (fun i => (signed_root_choice K L hp₂ hap i)⁻¹) Z j)
    (decomp : ∀ j, acRootSeries (fun i => (signed_root_choice K L hp₂ hap i)⁻¹) Z j =
      rationalCol 0 z * B 0 j + rationalCol 1 z * B 1 j),
    acRootSeries (fun i => (signed_root_choice K L hp₂ hap i)⁻¹) (regulator (ι (loc κ))) =
      (fun i => PowerSeries.map φ (col i (loc κ))) ᵥ* B ∧
    regulator z = Z ∧ ∃ A : Fin 2 → PowerSeries L,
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
      ∀ R : Submodule ℚ MW → W,
        (∀ U : Submodule ℚ MW, regulatorPairing (mordellLog q incl) (mordellHeight hhgt incl)
          ω η pair (Module.finBasis ℚ U) (R U) 1) →
        ∀ U : Submodule ℚ MW, U ≠ ⊥ → ((∃ t : L, t ≠ 0 ∧ R U = t • w) ↔ U = ⊤) := by
  intro W Sha hp₂ ap hap _ _ _ _ hrank d hd φ hφ series Z F coord I bad tam hc fin
    low r h g K _ _ _ M D _ _ _ κ lenH _ T _ loc ι z clear regulator col rationalCol compat
    B hB N _ _ lenG definitionPR reciprocity decomp
  have src := specialAC22 Wq base points lifted incl q hhgt l shared (Sha := Sha)
    hp₂ ap hap hrank d hd φ hφ series Z F coord bad tam hc fin low r h g K κ lenH
    loc ι z clear regulator col rationalCol compat B hB lenG definitionPR reciprocity decomp
  obtain ⟨matrixEq,regEq,A,clearA,uniqueA,get⟩ := src
  refine ⟨matrixEq,regEq,A,clearA,uniqueA,?_⟩
  intro ω hω hF hrel η e heω heη pair pω pη pωη pηω reg ac
  apply get ω hω hF hrel η e heω heη pair pω pη pωη pηω
  intro n₀ C₀ hinj kerEq finite det
  exact specialACVector32 ap φ Sha (∏ i ∈ bad, tam i) tors (incl (l (mordellGenerator p)).toAdd)
    (Fintype.card (Fin (finrank ℚ MW))) coord F ω reg hω hF hrel series _
    (specialSignedExpand33 coord p ap (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      F ω hω hF hrel _) (ac n₀ C₀ hinj kerEq finite det)

#print axioms specialACCommon33
end Q484.Signed
