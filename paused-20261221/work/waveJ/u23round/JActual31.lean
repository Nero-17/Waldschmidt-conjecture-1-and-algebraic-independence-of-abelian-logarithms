import Q484.SignedFull.ActualFull
namespace Q484.Signed
open Q484.Height Q484.Geometry WeierstrassCurve.Affine
open scoped TensorProduct CategoryTheory.MonObj Classical
local notation "Ω" => AlgebraicClosure ℚ
local notation "G" => (Ω ≃ₐ[ℚ] Ω)
local instance : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩

local instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
set_option maxRecDepth 8192
set_option maxHeartbeats 22000000 in
theorem signed_actual_three (a : ℤ) (trace : a = 3 ∨ a = -3)
    [DecidableEq Ω] (Wq : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ Wq.Point]
    [TopologicalSpace (Point (Wq.baseChange Ω))] [DiscreteTopology (Point (Wq.baseChange Ω))]
    (variety : AbelianVariety ℚ) (t : geometricPointComparison variety Wq)
    (milne : variety.MilneFiniteFlat) (pl : RationalLocalData)
    (tp : variety.pointsOver (AlgebraicClosure ℚ_[3]) ≃+ Point (Wq.baseChange (AlgebraicClosure ℚ_[3]))) :
    let E := Point (Wq.baseChange Ω)
    let M := ↥(galoisPrimary 3 E)
    letI := weierstrassAction Wq Ω
    letI := galoisPrimaryAction 3 E G
    letI := galoisPointContinuous Wq Ω
    letI := galoisPrimary_continuous 3 (Point (Wq.baseChange Ω)) G
    ∀
    {V J W Δ : Type*}
    
     [AddCommGroup J] [Module (PowerSeries ℤ_[3]) J] [AddCommGroup V] [Module ℤ_[3] V],
    let layers := cyclotomicLayer 3
    let N := ⨅ i, layers i
    letI : N.Normal := cyclotomicInfinity_normal 3
    let hd : Antitone layers := cyclotomicLayer_antitone 3
    let hclosed : ∀ i, IsClosed (layers i : Set G) := cyclotomicLayer_closed 3
    let hN : N = ⨅ i, layers i := rfl
    let vₚ : RationalPlace := some ⟨3,Fact.out⟩
    letI := kummerLocalAction Wq (rationalLocalAction vₚ)
    (∀ (i : ℕ) (y : kummerLocalPoints Wq (rationalLocalClosure vₚ)),
      (∀ g : rationalLocalGroup vₚ, (∀ z : rationalLocalClosure vₚ, z^(3^(i+1)) = 1 → g z = z) → g • y = y) → 3 • y = 0 → y = 0) →
    let L := Point (Wq.baseChange ℚ_[3])
    let placePoint : L →+ kummerLocalPoints Wq (rationalLocalClosure vₚ) := kummerPadicPoint 3 Wq
    letI : ∀ v, DistribMulAction (rationalLocalGroup v) (kummerLocalPoints Wq (rationalLocalClosure v)) :=
      fun v => kummerLocalAction Wq (rationalLocalAction v)
    let placeInc := fun v => kummerLocalInc Wq (pl.emb v)
    let S := kummerSelmerGroup pl.res placeInc (galoisPrimary 3 E).subtype
    let A := kummerShaGroup pl.res placeInc 3
    ∀
    (col : Fin 2 → J →ₗ[PowerSeries ℤ_[3]] PowerSeries ℤ_[3])
    [AddCommGroup W] [Module ℤ_[3] W] [Group Δ] [Fintype Δ]
    (act : Δ →* (W ≃ₗ[ℤ_[3]] W)) (res : V →ₗ[ℤ_[3]] W) (hinj : Function.Injective res)
    (fixed : ∀ g : Δ, ∀ x : V, act g (res x) = res x)
    (c₀ : W) (gen : V) (order : Fintype.card Δ = 3 - 1)
    (generate : Submodule.span ℤ_[3] (insert (res gen) (Set.range (fun g => act g c₀))) = ⊤)
    (trace_c : ∑ g : Δ, act g c₀ = ((a : ℤ_[3]) - 2) • res gen)
    (pair : J → W →ₗ[ℤ_[3]] ℤ_[3])
    (specialize : ∀ i j, PowerSeries.constantCoeff (col i j) =
      if i = 0 then -(a : ℤ_[3]) * (∑ g : Δ, pair j (act g c₀)) +
        ∑ g : Δ, pair j (act g (res gen)) else -(∑ g : Δ, pair j (act g c₀)))
    {D : Type*} [AddCommGroup D] [Fintype D]
    (inc : V →+ L) (red : L →+ D) (reductionExact : Function.Exact inc red)
    (hcard : (Fintype.card D : ℤ) = (3 : ℤ) + 1 - a)
    (integral : J → L →+ ℤ_[3])
    (onFormal : ∀ j v, integral j (inc v) = pair j (res v)),
    let away := cyclotomicAway N (selmerAwayGroup N vₚ pl.res (fun v => (placeInc v).comp (galoisPrimary 3 E).subtype))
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
      fun x => (kummerPadicPoint_range 3 Wq _).mp ⟨x,rfl⟩
    let div : ∀ n : ℕ, ∀ x : L, ∃ y : Vp, 3^n • y = placePoint x :=
      fun n x => kummerPadicDivision 3 Wq variety tp milne n (placePoint x)
    let U := kummerLayer 3 tower Vp
    let up := kummerLayerUp 3 tower Vp ht
    let locInf := kummerTowerRestriction 3 tower Vp ht N (pl.res vₚ) (placeInc vₚ) hres
    let resK := kummerLayerRes 3 tower placePoint fix div
    let V₀ := kummerLayer 3 (fun _ => (⊤ : Subgroup (rationalLocalGroup vₚ))) Vp
    ∀
    (down : ∀ n, U (n+1) →+ U n) (proj : ∀ n, J →+ U n)
    (f : ∀ n, U n →+ U n →+ ZMod (3 ^ n))
    (adj : ∀ n t u, f (n+1) t (up n (n+1) (Nat.le_succ n) u) =
      ↑(3 * (f n (down n t) u).val))
    (compat : ∀ n j, down n (proj (n+1) j) = proj n j)

    (cor : ∀ n, U n →+ V₀ n) (base : ∀ n, J →+ V₀ n)
    (basePair : ∀ n, V₀ n →+ kummerLayer 3 (fun _ => (⊤ : Subgroup (rationalLocalGroup vₚ))) Vp n →+ ZMod (3 ^ n))
    (adjBase : ∀ n v u, f n v (kummerLayerBaseRestriction 3 tower Vp n u) =
      basePair n (cor n v) u)
    (compatBase : ∀ n j, cor n (proj n j) = base n j)
    (kummerBase : ∀ n j x, basePair n (base n j)
      (kummerLayerRes 3 (fun _ => (⊤ : Subgroup (rationalLocalGroup vₚ))) placePoint fix div n x) =
      PadicInt.toZModPow n (integral j x)),
    let tate := (selmerSignedPairing 3 up down proj f adj compat).choose
    let closedTower : ∀ j, IsClosed (tower j : Set (rationalLocalGroup vₚ)) :=
      fun j => (hclosed j).preimage (pl.continuous_res vₚ)
    let hloc := kummerTowerRestriction_add_zero 3 tower Vp ht closedTower N (pl.res vₚ)
      (placeInc vₚ) hres (pl.continuous_res vₚ)
      (kummerLocalEquivariant Wq (pl.res vₚ) (rationalLocalAction vₚ) (pl.emb vₚ) (pl.comm vₚ))
    let B := fun j : Fin 2 => selmerSignedGroup away locInf tate (col j) hloc.1
    letI : ∀ n, (tower n).Normal := fun n => by
      change ((cyclotomicLayer 3 n).comap (pl.res vₚ)).Normal
      infer_instance
    ∀ (gammaLocal : rationalLocalGroup vₚ) (u : (PowerSeries ℤ_[3])ˣ)
    (invariant : ∀ n v w, f n (cyclotomicLayerConj 3 tower Vp gammaLocal n v)
      (cyclotomicLayerConj 3 tower Vp gammaLocal n w) = f n v w)
    (equiv : ∀ n j, proj n (u.val • j) = (cyclotomicLayerConj 3 tower Vp gammaLocal n).symm (proj n j)),
    let finiteCov := cyclotomic_tate_natural 3 tower Vp proj f gammaLocal u.val invariant equiv
    let towerGenerator := pl.res vₚ gammaLocal
    let cov := cyclotomic_covariance 3 tower Vp ht closedTower N (pl.res vₚ) (placeInc vₚ)
      hres (pl.continuous_res vₚ)
      (kummerLocalEquivariant Wq (pl.res vₚ) (rationalLocalAction vₚ) (pl.emb vₚ) (pl.comm vₚ))
      down proj f adj compat gammaLocal u.val finiteCov
    let σ := fun i : Fin 2 => cyclotomicStableEquiv (cyclotomicConj N M towerGenerator) (B i)
      (cyclotomic_signed_stable N _ locInf tate (col i) hloc.1 towerGenerator u cov)
    ∀
    [Module ℤ_[3] (KummerChar A)]
    [Module ℤ_[3] (KummerChar (Wq.Point ⊗[ℤ] ↥(kummerPrimary 3)))]
    [Module ℤ_[3] (KummerChar S)]
    [∀ i, Module ℤ_[3] (KummerChar (B i))]
    [∀ j, Module (PowerSeries ℤ_[3]) (KummerChar (B j))]
    [∀ i, IsScalarTower ℤ_[3] (PowerSeries ℤ_[3]) (KummerChar (B i))]


    (ξ : Fin 2 → PowerSeries ℤ_[3]) (lenS : ∀ j, Module.IsTorsion (PowerSeries ℤ_[3]) (KummerChar (B j)) → HasElementaryCharacteristic (KummerChar (B j)) (ξ j)) (zeroOfNonTorsion : ∀ j, ¬ Module.IsTorsion (PowerSeries ℤ_[3]) (KummerChar (B j)) → ξ j = 0)
    (pairing : ∀ i (χ : KummerChar (B i)) b,
      ((PowerSeries.X : PowerSeries ℤ_[3]) • χ) (σ i b) + χ (σ i b) = χ b),
    signedArithmetic Wq 3 a J col away locInf hloc.1 tate hloc.2 σ ξ A := by
  have ha : (↑(3 : ℕ) : ℤ) ∣ a := by
    rcases trace with rfl | rfl <;> norm_num
  exact @signed_actual_full 3 _ (by norm_num) a ha _ Wq _ _ _ variety t milne pl tp
end Q484.Signed
