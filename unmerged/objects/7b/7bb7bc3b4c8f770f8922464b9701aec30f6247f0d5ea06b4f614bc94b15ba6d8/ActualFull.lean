import Q484.SignedFull.Actual
import Q484.SignedFull.Unified

namespace Q484.Signed
open Module PowerSeries Filter
open scoped Matrix Topology
open Q484.Height Q484.Geometry WeierstrassCurve.Affine
open scoped TensorProduct CategoryTheory.MonObj Classical
local notation "Ω" => AlgebraicClosure ℚ
local notation "G" => (Ω ≃ₐ[ℚ] Ω)
local instance : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 22000000 in
theorem signed_actual_full {p : ℕ} [Fact p.Prime] (hp : 2 < p) (a : ℤ) (ha : (p : ℤ) ∣ a)
    [DecidableEq Ω] (Wq : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ Wq.Point]
    [TopologicalSpace (Point (Wq.baseChange Ω))] [DiscreteTopology (Point (Wq.baseChange Ω))]
    (variety : AbelianVariety ℚ) (t : geometricPointComparison variety Wq)
    (milne : variety.MilneFiniteFlat) (pl : RationalLocalData)
    (tp : variety.pointsOver (AlgebraicClosure ℚ_[p]) ≃+ Point (Wq.baseChange (AlgebraicClosure ℚ_[p]))) :
    let E := Point (Wq.baseChange Ω)
    let M := ↥(galoisPrimary p E)
    letI := weierstrassAction Wq Ω
    letI := galoisPrimaryAction p E G
    letI := galoisPointContinuous Wq Ω
    letI := galoisPrimary_continuous p (Point (Wq.baseChange Ω)) G
    ∀
    {V J W Δ : Type*}
    
     [AddCommGroup J] [Module (PowerSeries ℤ_[p]) J] [AddCommGroup V] [Module ℤ_[p] V],
    let layers := cyclotomicLayer p
    let N := ⨅ i, layers i
    letI : N.Normal := cyclotomicInfinity_normal p
    let hd : Antitone layers := cyclotomicLayer_antitone p
    let hclosed : ∀ i, IsClosed (layers i : Set G) := cyclotomicLayer_closed p
    let hN : N = ⨅ i, layers i := rfl
    let vₚ : RationalPlace := some ⟨p,Fact.out⟩
    letI := kummerLocalAction Wq (rationalLocalAction vₚ)
    (∀ (i : ℕ) (y : kummerLocalPoints Wq (rationalLocalClosure vₚ)),
      (∀ g : rationalLocalGroup vₚ, (∀ z : rationalLocalClosure vₚ, z^(p^(i+1)) = 1 → g z = z) → g • y = y) → p • y = 0 → y = 0) →
    let L := Point (Wq.baseChange ℚ_[p])
    let placePoint : L →+ kummerLocalPoints Wq (rationalLocalClosure vₚ) := kummerPadicPoint p Wq
    letI : ∀ v, DistribMulAction (rationalLocalGroup v) (kummerLocalPoints Wq (rationalLocalClosure v)) :=
      fun v => kummerLocalAction Wq (rationalLocalAction v)
    let placeInc := fun v => kummerLocalInc Wq (pl.emb v)
    let S := kummerSelmerGroup pl.res placeInc (galoisPrimary p E).subtype
    let A := kummerShaGroup pl.res placeInc p
    ∀
    (col : Fin 2 → J →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p])
    [AddCommGroup W] [Module ℤ_[p] W] [Group Δ] [Fintype Δ]
    (act : Δ →* (W ≃ₗ[ℤ_[p]] W)) (res : V →ₗ[ℤ_[p]] W) (hinj : Function.Injective res)
    (fixed : ∀ g : Δ, ∀ x : V, act g (res x) = res x)
    (c₀ : W) (gen : V) (order : Fintype.card Δ = p - 1)
    (generate : Submodule.span ℤ_[p] (insert (res gen) (Set.range (fun g => act g c₀))) = ⊤)
    (trace_c : ∑ g : Δ, act g c₀ = ((a : ℤ_[p]) - 2) • res gen)
    (pair : J → W →ₗ[ℤ_[p]] ℤ_[p])
    (specialize : ∀ i j, PowerSeries.constantCoeff (col i j) =
      if i = 0 then -(a : ℤ_[p]) * (∑ g : Δ, pair j (act g c₀)) +
        ∑ g : Δ, pair j (act g (res gen)) else -(∑ g : Δ, pair j (act g c₀)))
    {D : Type*} [AddCommGroup D] [Fintype D]
    (inc : V →+ L) (red : L →+ D) (reductionExact : Function.Exact inc red)
    (hcard : (Fintype.card D : ℤ) = (p : ℤ) + 1 - a)
    (integral : J → L →+ ℤ_[p])
    (onFormal : ∀ j v, integral j (inc v) = pair j (res v)),
    let away := cyclotomicAway N (selmerAwayGroup N vₚ pl.res (fun v => (placeInc v).comp (galoisPrimary p E).subtype))
    let Vp := kummerLocalPoints Wq (rationalLocalClosure vₚ)
    letI : TopologicalSpace Vp := ⊥
    letI : DiscreteTopology Vp := ⟨rfl⟩
    letI := localPointContinuous Wq vₚ
    let tower := fun n => (layers n).comap (pl.res vₚ)
    let ht : Antitone tower := fun _ _ h _ hg => hd h hg
    let hres : ∀ g : kummerInfinityGroup tower, pl.res vₚ g.val ∈ N := fun g => by
      rw [hN, Subgroup.mem_iInf]
      exact fun n => (iInf_le tower n : (⨅ j, tower j) ≤ tower n) g.property
    let fix : ∀ (x : L) (g : rationalLocalGroup vₚ), g • placePoint x = placePoint x :=
      fun x => (kummerPadicPoint_range p Wq _).mp ⟨x,rfl⟩
    let div : ∀ n : ℕ, ∀ x : L, ∃ y : Vp, p^n • y = placePoint x :=
      fun n x => kummerPadicDivision p Wq variety tp milne n (placePoint x)
    let U := kummerLayer p tower Vp
    let up := kummerLayerUp p tower Vp ht
    let locInf := kummerTowerRestriction p tower Vp ht N (pl.res vₚ) (placeInc vₚ) hres
    let resK := kummerLayerRes p tower placePoint fix div
    let V₀ := kummerLayer p (fun _ => (⊤ : Subgroup (rationalLocalGroup vₚ))) Vp
    ∀
    (down : ∀ n, U (n+1) →+ U n) (proj : ∀ n, J →+ U n)
    (f : ∀ n, U n →+ U n →+ ZMod (p ^ n))
    (adj : ∀ n t u, f (n+1) t (up n (n+1) (Nat.le_succ n) u) =
      ↑(p * (f n (down n t) u).val))
    (compat : ∀ n j, down n (proj (n+1) j) = proj n j)

    (cor : ∀ n, U n →+ V₀ n) (base : ∀ n, J →+ V₀ n)
    (basePair : ∀ n, V₀ n →+ kummerLayer p (fun _ => (⊤ : Subgroup (rationalLocalGroup vₚ))) Vp n →+ ZMod (p ^ n))
    (adjBase : ∀ n v u, f n v (kummerLayerBaseRestriction p tower Vp n u) =
      basePair n (cor n v) u)
    (compatBase : ∀ n j, cor n (proj n j) = base n j)
    (kummerBase : ∀ n j x, basePair n (base n j)
      (kummerLayerRes p (fun _ => (⊤ : Subgroup (rationalLocalGroup vₚ))) placePoint fix div n x) =
      PadicInt.toZModPow n (integral j x)),
    let tate := (selmerSignedPairing p up down proj f adj compat).choose
    let closedTower : ∀ j, IsClosed (tower j : Set (rationalLocalGroup vₚ)) :=
      fun j => (hclosed j).preimage (pl.continuous_res vₚ)
    let hloc := kummerTowerRestriction_add_zero p tower Vp ht closedTower N (pl.res vₚ)
      (placeInc vₚ) hres (pl.continuous_res vₚ)
      (kummerLocalEquivariant Wq (pl.res vₚ) (rationalLocalAction vₚ) (pl.emb vₚ) (pl.comm vₚ))
    let B := fun j : Fin 2 => selmerSignedGroup away locInf tate (col j) hloc.1
    letI : ∀ n, (tower n).Normal := fun n => by
      change ((cyclotomicLayer p n).comap (pl.res vₚ)).Normal
      infer_instance
    ∀ (gammaLocal : rationalLocalGroup vₚ) (u : (PowerSeries ℤ_[p])ˣ)
    (invariant : ∀ n v w, f n (cyclotomicLayerConj p tower Vp gammaLocal n v)
      (cyclotomicLayerConj p tower Vp gammaLocal n w) = f n v w)
    (equiv : ∀ n j, proj n (u.val • j) = (cyclotomicLayerConj p tower Vp gammaLocal n).symm (proj n j)),
    let finiteCov := cyclotomic_tate_natural p tower Vp proj f gammaLocal u.val invariant equiv
    let towerGenerator := pl.res vₚ gammaLocal
    let cov := cyclotomic_covariance p tower Vp ht closedTower N (pl.res vₚ) (placeInc vₚ)
      hres (pl.continuous_res vₚ)
      (kummerLocalEquivariant Wq (pl.res vₚ) (rationalLocalAction vₚ) (pl.emb vₚ) (pl.comm vₚ))
      down proj f adj compat gammaLocal u.val finiteCov
    let σ := fun i : Fin 2 => cyclotomicStableEquiv (cyclotomicConj N M towerGenerator) (B i)
      (cyclotomic_signed_stable N _ locInf tate (col i) hloc.1 towerGenerator u cov)
    ∀
    [Module ℤ_[p] (KummerChar A)]
    [Module ℤ_[p] (KummerChar (Wq.Point ⊗[ℤ] ↥(kummerPrimary p)))]
    [Module ℤ_[p] (KummerChar S)]
    [∀ i, Module ℤ_[p] (KummerChar (B i))]
    [∀ j, Module (PowerSeries ℤ_[p]) (KummerChar (B j))]
    [∀ i, IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) (KummerChar (B i))]


    (ξ : Fin 2 → PowerSeries ℤ_[p]) (lenS : ∀ j, Module.IsTorsion (PowerSeries ℤ_[p]) (KummerChar (B j)) → HasElementaryCharacteristic (KummerChar (B j)) (ξ j)) (zeroOfNonTorsion : ∀ j, ¬ Module.IsTorsion (PowerSeries ℤ_[p]) (KummerChar (B j)) → ξ j = 0)
    (pairing : ∀ i (χ : KummerChar (B i)) b,
      ((PowerSeries.X : PowerSeries ℤ_[p]) • χ) (σ i b) + χ (σ i b) = χ b),
    let Sha := ↥A
    let S := selmerStrictGroup away locInf hloc.1
    let N := KummerChar S
    let inc := fun i => selmerStrictInclusion away locInf hloc.1 tate (col i)
    let loc := fun i => selmerStrictLoc away locInf hloc.1 tate (col i) hloc.2
    ∀ [Module (PowerSeries ℤ_[p]) N] (perfect : Function.Surjective tate)
    (hr : 0 < finrank ℤ Wq.Point)
    {K : Type*} {L : Type*} {W τ : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    [Algebra K L] (φ : ℤ_[p] →+* L) (hφ : Function.Injective φ)
    [AddCommGroup W] [Module L W]
    [Fintype τ] [DecidableEq τ]
    [TopologicalSpace L] [T2Space L]
    (V Z f : Fin 2 → PowerSeries L)
    (A : Matrix (Fin 2) (Fin 2) (PowerSeries L))
    {h g : PowerSeries ℤ_[p]} (e : ℕ)
    (roots : Fin 2 → L)
    (poly : ∀ i, roots i ^ 2 - algebraMap K L (a : K) * roots i + algebraMap K L (p : K) = 0)
    (sep : roots 0 ≠ roots 1)
    (decomp : ∀ j, acRootSeries (fun i => (roots i)⁻¹) Z j = f 0 * sprungColumns A roots 0 j + f 1 * sprungColumns A roots 1 j)
    {M : Type*}
    [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M] [Module.IsTorsionFree (PowerSeries ℤ_[p]) M]
    (rank : Module.rank (PowerSeries ℤ_[p]) M = 1) (κ : M)
    (restriction : M →ₗ[PowerSeries ℤ_[p]] J)
    (surj : ∀ i, Function.Surjective (col i))
    (hsmul : ∀ j (r : PowerSeries ℤ_[p]) (χ : KummerChar (B j)) (x : S),
      (r • χ) (inc j x) = (r • kummerPull (inc j) χ) x)
    (lin : ∀ j (r : PowerSeries ℤ_[p]) (z : J),
      kummerPull (loc j) (tate (r • z)) = r • kummerPull (loc j) (tate z))
    (dual : ∀ i, f i ≠ 0 → ∀ z,
      (∀ b, tate z (loc i b) = 0) ↔ ∃ m, col i (restriction m) = col i z)
    (htor : Module.IsTorsion (PowerSeries ℤ_[p]) N)
    (lenH : HasElementaryCharacteristic (M ⧸ (PowerSeries ℤ_[p]) ∙ κ) h)
    (lenG : HasElementaryCharacteristic N g)
    {Frac : Type*} [Field Frac] (emb : PowerSeries L →+* Frac) (hemb : Function.Injective emb)
    (coleman : ∀ i, PowerSeries.map φ (col i (restriction κ)) = C (φ ((p : ℤ_[p]) ^ e)) * f i)
    (fraction : ∀ i, emb (V i) = emb (C (φ ((p : ℤ_[p]) ^ e))) * emb (Z i) *
      emb (PowerSeries.map φ g) / emb (PowerSeries.map φ h))
    (Q : (ℚ ⊗[ℤ] Wq.Point) →ₗ[ℚ] L) (T : (ℚ ⊗[ℤ] Wq.Point) →ₗ[ℚ] (ℚ ⊗[ℤ] Wq.Point) →ₗ[ℚ] L) (hs : ∀ x y, T x y = T y x)
    (base : Basis (Fin (finrank ℤ Wq.Point)) ℤ (Wq.Point ⧸ Submodule.torsion ℤ Wq.Point))
    (points : Fin (finrank ℤ Wq.Point) → Wq.Point)
    (lifted : ∀ i, (Submodule.torsion ℤ Wq.Point).mkQ (points i) = base i)
    {U : Submodule ℚ (ℚ ⊗[ℤ] Wq.Point)} (basis : Basis τ ℚ U)
    (q : (Fin (finrank ℚ (ℚ ⊗[ℤ] Wq.Point))) → L) (H : Sym2 (Fin (finrank ℚ (ℚ ⊗[ℤ] Wq.Point))) → L) (hi : AlgebraicIndependent K (Sum.elim q H))
    (entries : Sum.elim q H = directionEntries Q T hs (mordell_basis Wq.Point base points lifted).choose)
    (α β d : K) (x y : L)
    {PrimeIndex : Type*} (bad : Finset PrimeIndex) (tamagawa : PrimeIndex → ℕ) (logarithm : L)
    (hc : ∀ v ∈ bad, 0 < tamagawa v) (hlog : logarithm ≠ 0)
    (hd : d ≠ 0)
    (limit : ∀ k i j, Tendsto (fun n => coeff k (sprungApprox p (a : L) n i j))
      atTop (𝓝 (coeff k (A i j))))
    (low : ∀ k < Fintype.card (Fin (finrank ℚ (ℚ ⊗[ℤ] Wq.Point))), signedRowCoeff k V = 0)
    (F : Module.End L W) (ω η reg : W) (coord dω : W ≃ₗ[L] (Fin 2 → L))
    (hω : coord ω = ![1,0]) (hF : coord (F ω) = ![0,1])
    (hrel : F (F ω) = (algebraMap K L (a : K)/algebraMap K L (p : K)) • F ω -
      (1/algebraMap K L (p : K)) • ω)
    (hdω : dω ω = ![1,0]) (hdη : dω η = ![0,1])
    (hchange : F ω = algebraMap K L α • ω + algebraMap K L β • η)
    (hreg : coord reg = ![x,y])
    (pair : W →ₗ[L] W →ₗ[L] L)
    (pω : pair ω ω = 0) (pη : pair η η = 0)
    (pωη : pair ω η = algebraMap K L d) (pηω : pair η ω = -algebraMap K L d)
    (raw : ∀ c : K, pair reg (η + algebraMap K L c • ω) =
      ((-2 : L) • ((Matrix.of fun i j => H s(i,j)) +
        algebraMap K L c • Matrix.vecMulVec q q)).det /
          (algebraMap K L ((Submodule.span ℤ (Set.range points)).toAddSubgroup.index : K))^2 /
          pair ω (η + algebraMap K L c • ω) ^ (Fintype.card (Fin (finrank ℚ (ℚ ⊗[ℤ] Wq.Point))) - 1))
    {δ : Type*} [Fintype δ] [DecidableEq δ]
    (C₀ : Matrix (Fin (finrank ℚ (ℚ ⊗[ℤ] Wq.Point))) δ L) (hinj : Function.Injective C₀.mulVec)
    (hker : ∀ x, q ⬝ᵥ x = 0 ↔ ∃ y, C₀ *ᵥ y = x)
    (ac : Finite Sha →
      (Matrix.transpose C₀ * (algebraMap K L (-2/d) • (Matrix.of fun i j => H s(i,j))) * C₀).det ≠ 0 → ∃ u : ℤ_[p]ˣ, signedRowCoeff (Fintype.card (Fin (finrank ℚ (ℚ ⊗[ℤ] Wq.Point)))) V =
      coord ((φ (u : ℤ_[p]) * bsdScalar Sha (∏ v ∈ bad, tamagawa v) (Nat.card (Submodule.torsion ℤ Wq.Point)) logarithm (Fintype.card (Fin (finrank ℚ (ℚ ⊗[ℤ] Wq.Point))))) •
        (((1-F)^2 : Module.End L W) reg)))
    (sprung : f 0 ≠ 0 → ∃ (n : ℕ) (g : PowerSeries ℤ_[p]),
      PowerSeries.map φ g = C (φ ((p : ℤ_[p]) ^ n)) * f 0 ∧
      Ideal.span {g} ≤ Ideal.span {ξ 0}),
    (
    (∀ i, (ξ i).order = (finrank ℤ Wq.Point) ↔ Finite Sha) ∧
    (Finite Sha → ∀ i, (Finite (groupNatural ((σ i).toAddMonoidHom - AddMonoidHom.id (B i))).ker ∧
      Finite ((B i ⧸ ((σ i).toAddMonoidHom - AddMonoidHom.id (B i)).range) ⧸
        (groupNatural ((σ i).toAddMonoidHom - AddMonoidHom.id (B i))).range)) ∧
      ∀ (I : Ideal (PowerSeries ℤ_[p])) [I.IsPrime], I = Ideal.span {PowerSeries.X} →
        Nonempty ((Localization I.primeCompl ⊗[PowerSeries ℤ_[p]] KummerChar (B i))
          ≃ₗ[Localization I.primeCompl] (Fin (finrank ℤ Wq.Point) → Localization I.primeCompl ⧸
            Ideal.span {algebraMap (PowerSeries ℤ_[p]) (Localization I.primeCompl) PowerSeries.X}))) ∧
    AlgebraicIndependent K (fun j : Bool =>
      if j then signedRegulator q H ((-2/d) ^ Fintype.card (Fin (finrank ℚ (ℚ ⊗[ℤ] Wq.Point))) / ((Nat.card (Submodule.torsion ℤ Wq.Point)) : K)^2)
        (signedSlope α β (2-(a : K)) ((1-(p : K))/(p : K)))
      else signedRegulator q H ((-2/d) ^ Fintype.card (Fin (finrank ℚ (ℚ ⊗[ℤ] Wq.Point))) / ((Nat.card (Submodule.torsion ℤ Wq.Point)) : K)^2)
        (signedSlope α β ((p : K) - ((a : K) - 1)^2) (2-(a : K)))) ∧
    (Finite Sha →
    (∀ i, (ξ i).order = Fintype.card (Fin (finrank ℚ (ℚ ⊗[ℤ] Wq.Point)))) ∧
    (∃ w : ℤ_[p]ˣ, coeff (Fintype.card (Fin (finrank ℚ (ℚ ⊗[ℤ] Wq.Point)))) (PowerSeries.map φ (ξ 0)) =
      bsdScalar Sha (∏ v ∈ bad, tamagawa v) (Nat.card (Submodule.torsion ℤ Wq.Point)) logarithm (Fintype.card (Fin (finrank ℚ (ℚ ⊗[ℤ] Wq.Point)))) * signedRegulator q H ((-2/d) ^ Fintype.card (Fin (finrank ℚ (ℚ ⊗[ℤ] Wq.Point))) / ((Nat.card (Submodule.torsion ℤ Wq.Point)) : K)^2)
          (signedSlope α β ((p : K) - ((a : K) - 1)^2) (2-(a : K))) * φ (w : ℤ_[p])) ∧
    (∃ w : ℤ_[p]ˣ, coeff (Fintype.card (Fin (finrank ℚ (ℚ ⊗[ℤ] Wq.Point)))) (PowerSeries.map φ (ξ 1)) =
      bsdScalar Sha (∏ v ∈ bad, tamagawa v) (Nat.card (Submodule.torsion ℤ Wq.Point)) logarithm (Fintype.card (Fin (finrank ℚ (ℚ ⊗[ℤ] Wq.Point)))) * signedRegulator q H ((-2/d) ^ Fintype.card (Fin (finrank ℚ (ℚ ⊗[ℤ] Wq.Point))) / ((Nat.card (Submodule.torsion ℤ Wq.Point)) : K)^2)
          (signedSlope α β (2-(a : K)) ((1-(p : K))/(p : K))) * φ (w : ℤ_[p])) ∧
    (∃ n : ℕ, Fintype.card (Fin (finrank ℚ (ℚ ⊗[ℤ] Wq.Point))) ≤ n ∧ (∀ i, (f i).order = n) ∧
      coeff n (f 0) / coeff n (f 1) =
        algebraMap K L ((p : K) - ((a : K) - 1)^2) * signedRegulator q H ((-2/d) ^ Fintype.card (Fin (finrank ℚ (ℚ ⊗[ℤ] Wq.Point))) / ((Nat.card (Submodule.torsion ℤ Wq.Point)) : K)^2)
          (signedSlope α β ((p : K) - ((a : K) - 1)^2) (2-(a : K))) /
        (algebraMap K L (2-(a : K)) * signedRegulator q H ((-2/d) ^ Fintype.card (Fin (finrank ℚ (ℚ ⊗[ℤ] Wq.Point))) / ((Nat.card (Submodule.torsion ℤ Wq.Point)) : K)^2)
          (signedSlope α β (2-(a : K)) ((1-(p : K))/(p : K)))) ∧
      Transcendental K (coeff n (f 0) / coeff n (f 1))) ∧
    AlgebraicIndependent K f)) ∧
    (Finite Sha → ∃ n : ℕ, (∀ k < n, signedRowCoeff k Z = 0) ∧ signedRowCoeff n Z ≠ 0 ∧
      let w := correctDeRham coord (algebraMap K L (p : K)) (algebraMap K L (a : K)) (signedRowCoeff n Z)
      coord (((1-F)^2 : Module.End L W) w) = signedRowCoeff n Z ∧
      let corrected := fun i : Bool => if i then -(dω w 1) else dω w 0
      (∃ t : L, t ≠ 0 ∧ corrected = t • basisPR Q T ((mordell_basis Wq.Point base points lifted).choose.map (Submodule.topEquiv).symm)) ∧
      ((∃ t : L, t ≠ 0 ∧ ∀ i, basisPR Q T basis i = t * corrected i) ↔ U = ⊤)) := by
  intro E M V J W Δ _ _ _ _ layers N hd hclosed hN vₚ localZero
  intro L placePoint placeInc S A col _ _ _ _ act res hinj fixed c₀ gen order generate trace_c pair specialize D _ _ inc red reductionExact hcard integral onFormal away
  intro Vp tower ht hres fix div U up locInf resK V₀ down proj f adj compat cor base basePair adjBase compatBase kummerBase tate closedTower hloc B gammaLocal u invariant equiv finiteCov towerGenerator cov σ _ _ _ _ _ _ ξ lenS zeroOfNonTorsion pairing
  intro Sha strict dual inclusion loc _ perfect hr
  intro K L' W' τ _ _ _ _ _ φ hφ _ _ _ _ _ _ V' Z f' A' h g e roots poly sep decomp
  intro M' _ _ _ rank κ restriction surj hsmul lin exactPT htor lenH lenG Frac _ emb hemb
  intro coleman fraction Q T hs basisInt points lifted U' basis q H hi entries α β d x y
  intro PrimeIndex bad tamagawa logarithm hc hlog hd limit low F ω η reg coord dω hω hF hrel
  intro hdω hdη hchange hreg pair' pω pη pωη pηω raw δ _ _ C₀ hinj' hker ac sprung
  exact selmer_mordell_signed Wq p a J col away locInf hloc.1 tate hloc.2 perfect σ ξ Sha hr
    (selmer_signed_actual hp a ha Wq variety t milne pl tp localZero col act res hinj fixed
      c₀ gen order generate trace_c pair specialize inc red reductionExact hcard integral onFormal
      down proj f adj compat cor base basePair adjBase compatBase kummerBase gammaLocal u
      invariant equiv ξ lenS zeroOfNonTorsion pairing)
    hp ha φ hφ V' Z f' A' e roots poly sep decomp rank κ restriction surj hsmul lin exactPT
    htor lenH lenG emb hemb coleman fraction Q T hs basisInt points lifted basis q H hi entries
    α β d x y bad tamagawa logarithm hc hlog hd limit low F ω η reg coord dω hω hF hrel hdω hdη
    hchange hreg pair' pω pη pωη pηω raw C₀ hinj' hker ac sprung

#print axioms signed_actual_full
end Q484.Signed
