import Q484.SignedFull.KatoSignRational23
import Q484.SignedFull.KatoLimitTrace23
namespace Q484.Signed
open Q484.Mixed Module Matrix PowerSeries Q484.Height Q484.HeightGrid
open scoped Matrix Classical TensorProduct
variable (Wq : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ Wq.Point]
local notation "MW" => (ℚ ⊗[ℤ] Wq.Point)
local notation "tors" => (Nat.card (Submodule.torsion ℤ Wq.Point))
local notation "rkMW" => (finrank ℤ Wq.Point)
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

theorem katoSignLimit23
{G B₀ : ℕ → Type} {Δ M₀ : Type} [∀ n, Group (G n)]
    [∀ n, Group (B₀ n)] [∀ n, Fintype (B₀ n)] [Group Δ] [Fintype Δ]
    [TopologicalSpace Δ] [DiscreteTopology Δ] [AddCommGroup M₀]
    [TopologicalSpace M₀] [IsTopologicalAddGroup M₀]
    [∀ n, DistribMulAction (G n) M₀] [∀ n, TopologicalSpace (G n)]
    [∀ n, IsTopologicalGroup (G n)] [∀ n, ContinuousSMul (G n) M₀]
    (π : ∀ n, G n →* Δ) (ρ : ∀ n, G n →* B₀ n) (hπ : ∀ n, Continuous (π n))
    (e : ∀ n, (ρ n).ker ≃* G (n+1))
    (he : ∀ n (x : (ρ n).ker), π (n+1) (e n x) = π n x)
    (act₀ : ∀ n x (m : M₀), e n x • m = (x : G n) • m)
    (s : ∀ n, Δ → (ρ n).ker) (hs : ∀ n x, π n (s n x) = x)
    (t : ∀ n, B₀ n → (π n).ker) (ht : ∀ n y, ρ n (t n y) = y)
    (d₀ : ∀ n, katoHOne22 (G (n+1)) M₀ →+ katoHOne22 (G n) M₀)
    (u : ∀ n, katoHOne22 (π (n+1)).ker M₀ →+ katoHOne22 (π n).ker M₀)
    (hd₀ : ∀ n a (f : G (n+1) → M₀), a.val = QuotientAddGroup.mk f →
      (d₀ n a).val = QuotientAddGroup.mk
        (katoTransfer22 (ρ n) (fun y => (t n y : G n)) (ht n) (fun x => f (e n x))))
    (hu : ∀ n a (f : (π (n+1)).ker → M₀), a.val = QuotientAddGroup.mk f →
      (u n a).val = QuotientAddGroup.mk (katoTransfer22 ((ρ n).comp (π n).ker.subtype) (t n) (ht n)
        (fun x => f (katoUpper23 (π n) (ρ n) (π (n+1)) (e n) (he n) x)))) :
    ∃ (R : katoCompatible22 (A := fun n => katoHOne22 (G n) M₀) d₀ →+ katoCompatible22 (A := fun n => katoHOne22 (π n).ker M₀) u)
      (C : katoCompatible22 (A := fun n => katoHOne22 (π n).ker M₀) u →+ katoCompatible22 (A := fun n => katoHOne22 (G n) M₀) d₀)
      (A : Δ → katoCompatible22 (A := fun n => katoHOne22 (π n).ker M₀) u →+ katoCompatible22 (A := fun n => katoHOne22 (π n).ker M₀) u),
      ∀     {L : Type} {p : ℕ} [Fact p.Prime] [Field L] [CharZero L]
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
    [Module (PowerSeries ℤ_[p]) (katoCompatible22 (A := fun n => katoHOne22 (G n) M₀) d₀)] [Module (PowerSeries ℤ_[p]) D]
    {T H : Type} [AddCommGroup T] [AddCommGroup H] [Module (PowerSeries ℤ_[p]) H]
    (globalMap : (katoCompatible22 (A := fun n => katoHOne22 (G n) M₀) d₀) →ₗ[PowerSeries ℤ_[p]] H)
    [IsLocalizedModule (Submonoid.powers (p : PowerSeries ℤ_[p])) globalMap]
    {U : Type} [AddCommGroup U] [Module ℚ_[p] H] [Module ℚ_[p] U]
    (order : Fintype.card Δ = p - 1)
     [Module (PowerSeries ℤ_[p]) (katoCompatible22 (A := fun n => katoHOne22 (π n).ker M₀) u)] [Module (PowerSeries ℤ_[p]) U]
    (up : (katoCompatible22 (A := fun n => katoHOne22 (π n).ker M₀) u) →ₗ[PowerSeries ℤ_[p]] U)
    [IsLocalizedModule (Submonoid.powers (p : PowerSeries ℤ_[p])) up]
    (act : Δ →* (U ≃ₗ[ℚ_[p]] U)) (res : H →ₗ[ℚ_[p]] U) (cor : U →ₗ[ℚ_[p]] H)
    (hr : ∀ b, res (globalMap b) = up (R b)) (hc₁ : ∀ b, cor (up b) = globalMap (C b))
    (ha : ∀ x b, act x (up b) = up (A x b))
    (upstairs : U) (loc : (katoCompatible22 (A := fun n => katoHOne22 (G n) M₀) d₀) →ₗ[PowerSeries ℤ_[p]] D) (ι : D →+ T)
    (rationalLoc : H →+ T) (commutes : ∀ x, ι (loc x) = rationalLoc (globalMap x))
    (regulator : T →+ (Fin 2 → PowerSeries L))
    (col : Fin 2 → D →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p])
    (rationalCol : Fin 2 → T →+ PowerSeries L)
    (compat : ∀ i x, rationalCol i (ι x) = PowerSeries.map φ (col i x))
    (B : Matrix (Fin 2) (Fin 2) (PowerSeries L))
    (hB : (B.map constantCoeff).det ≠ 0)
    {N : Type} [AddCommGroup N] [Module (PowerSeries ℤ_[p]) N]
    (lenG : HasElementaryCharacteristic N g)
    , let positive := ((↑(p - 1) : ℚ_[p])⁻¹) • cor upstairs
    let projected := ((↑(p - 1) : ℚ_[p])⁻¹) • ∑ σ : Δ, act σ upstairs
    ∀ (reciprocity : ∀ j, acRootSeries (fun i => (signed_root_choice K L hp₂ hap i)⁻¹) (regulator (rationalLoc positive)) j =
      acRootSeries (fun i => (signed_root_choice K L hp₂ hap i)⁻¹) Z j)
    (decomp : ∀ j, acRootSeries (fun i => (signed_root_choice K L hp₂ hap i)⁻¹) Z j =
      rationalCol 0 (rationalLoc positive) * B 0 j + rationalCol 1 (rationalLoc positive) * B 1 j),
    res positive = projected ∧ (∀ σ : Δ, act σ projected = projected) ∧
    ((↑(p - 1) : ℚ_[p])⁻¹) • cor projected = positive ∧
    ∃ (κ : (katoCompatible22 (A := fun n => katoHOne22 (G n) M₀) d₀)) (r : ℕ), globalMap κ = (p ^ r : ℕ) • positive ∧
      ι (loc κ) = (p ^ r : ℕ) • rationalLoc positive ∧
    ∀ (h : PowerSeries ℤ_[p])
    (lenH : HasElementaryCharacteristic ((katoCompatible22 (A := fun n => katoHOne22 (G n) M₀) d₀) ⧸ (PowerSeries ℤ_[p]) ∙ κ) h)
,
    (∀ {N₁ (katoCompatible22 (A := fun n => katoHOne22 (G n) M₀) d₀)₁ H₁ : Type*} [Group N₁] [TopologicalSpace N₁] [AddCommGroup (katoCompatible22 (A := fun n => katoHOne22 (G n) M₀) d₀)₁]
    [DistribMulAction N₁ (katoCompatible22 (A := fun n => katoHOne22 (G n) M₀) d₀)₁] [TopologicalSpace (katoCompatible22 (A := fun n => katoHOne22 (G n) M₀) d₀)₁] [IsTopologicalAddGroup (katoCompatible22 (A := fun n => katoHOne22 (G n) M₀) d₀)₁]
    [AddCommGroup H₁] (away : AddSubgroup (N₁ → (katoCompatible22 (A := fun n => katoHOne22 (G n) M₀) d₀)₁)) (locInf : (N₁ → (katoCompatible22 (A := fun n => katoHOne22 (G n) M₀) d₀)₁) → H₁)
    (hloc : ∀ a b, a ∈ signedCocycles N₁ (katoCompatible22 (A := fun n => katoHOne22 (G n) M₀) d₀)₁ → b ∈ signedCocycles N₁ (katoCompatible22 (A := fun n => katoHOne22 (G n) M₀) d₀)₁ →
      locInf (a + b) = locInf a + locInf b)
    (tate : D →+ H₁ →+ AddCircle (1 : ℚ)) (hz : ∀ m, locInf (signedCoboundary N₁ (katoCompatible22 (A := fun n => katoHOne22 (G n) M₀) d₀)₁ m) = 0)
    (perfect : Function.Surjective tate) 
    , let S := selmerStrictGroup away locInf hloc
    let B := fun j => selmerSignedGroup away locInf tate (col j) hloc
    let inc := fun j => selmerStrictInclusion away locInf hloc tate (col j)
    let locPT := fun j => selmerStrictLoc away locInf hloc tate (col j) hz
    ∀ [Module (PowerSeries ℤ_[p]) (KummerChar S)]
      [∀ j, Module (PowerSeries ℤ_[p]) (KummerChar (B j))]
      (hsmul : ∀ j (r : PowerSeries ℤ_[p]) (χ : KummerChar (B j)) (x : S),
        (r • χ) (inc j x) = (r • kummerPull (inc j) χ) x)
      (lin : ∀ j (r : PowerSeries ℤ_[p]) (v : D),
        kummerPull (locPT j) (tate (r • v)) = r • kummerPull (locPT j) (tate v))
      [Module.IsTorsionFree (PowerSeries ℤ_[p]) (katoCompatible22 (A := fun n => katoHOne22 (G n) M₀) d₀)]
      (rank : Module.rank (PowerSeries ℤ_[p]) (katoCompatible22 (A := fun n => katoHOne22 (G n) M₀) d₀) = 1)
      (surj : ∀ i, Function.Surjective (col i)) (nonzero : ∀ i, rationalCol i (rationalLoc positive) ≠ 0)
      (sprung : ∀ i, rationalCol i (rationalLoc positive) ≠ 0 → ∀ x,
        (∀ b, tate x (locPT i b) = 0) ↔ ∃ m, col i (loc m) = col i x)
      (htor : Module.IsTorsion (PowerSeries ℤ_[p]) (KummerChar S))
      {ξ : Fin 2 → PowerSeries ℤ_[p]} (hg : HasElementaryCharacteristic (KummerChar S) g)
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
  obtain ⟨R,C,A,tr,deg⟩ := katoLimitTrace23 π ρ hπ e he act₀ s hs t ht d₀ u hd₀ hu
  refine ⟨R,C,A,?_⟩
  intro L p _ _ _ base points lifted incl q height localHeight hhgt l shared
    W Sha hp₂ ap hap _ _ _ _ hrank d hd φ hφ series Z F coord I bad tam hc fin
    low g K _ _ _ D _ _ _ T H _ _ _ globalMap _ U _ _ _
    order _ _ up _ act res cor hr hc₁ ha upstairs loc ι rationalLoc commutes
    regulator col rationalCol compat B hB N _ _ lenG positive projected reciprocity decomp
  exact katoSignRational23 Wq base points lifted incl q hhgt l shared (Sha := Sha)
    hp₂ ap hap hrank d hd φ hφ series Z F coord bad tam hc fin low g K
    globalMap order up R C A tr deg act res cor hr hc₁ ha upstairs loc ι rationalLoc commutes
    regulator col rationalCol compat B hB lenG reciprocity decomp

#print axioms katoSignLimit23
end Q484.Signed


