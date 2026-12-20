import Q484.SignedFull.UnifiedOrbit
import Q484.SignedDirection.UnifiedActualStrict
namespace Q484.Signed
open Q484.Height Q484.Geometry WeierstrassCurve.Affine
open scoped TensorProduct CategoryTheory.MonObj Classical
local notation "Ω" => AlgebraicClosure ℚ


local instance : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩
section
open scoped PowerSeries.WithPiTopology
variable {G M H J : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M]
    [AddCommGroup H] [AddCommGroup J] {p : ℕ} [Fact p.Prime] [Module (PowerSeries ℤ_[p]) J]
    (N : Subgroup G) [N.Normal] (A : AddSubgroup (N → M))
    (locInf : (N → M) → H)
    (tate : J →+ H →+ AddCircle (1 : ℚ))
    (col : Fin 2 → J →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p])
    (hloc : ∀ a b, a ∈ signedCocycles N M → b ∈ signedCocycles N M →
      locInf (a + b) = locInf a + locInf b)
    (gammaG : G) (u : (PowerSeries ℤ_[p])ˣ)
    (cov : ∀ b : N → M, b ∈ signedCocycles N M →
      ∀ j : J, tate j (locInf (fun n : N => gammaG • b (signedConj N gammaG n))) =
        tate (u.val • j) (locInf b))


set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable (Wq : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ Wq.Point]
    (a : ℤ) (hp : 2 < p) (ha : (p : ℤ) ∣ a)
    (hz : ∀ m, locInf (signedCoboundary N M m) = 0)
    (σ : ∀ i, ↥(selmerSignedGroup (cyclotomicAway N A) locInf tate (col i) hloc) ≃+
      ↥(selmerSignedGroup (cyclotomicAway N A) locInf tate (col i) hloc))
    [∀ i, Module (PowerSeries ℤ_[p]) (KummerChar (selmerSignedGroup (cyclotomicAway N A) locInf tate (col i) hloc))]
    (ξ : Fin 2 → PowerSeries ℤ_[p]) (Sha : Type*) [Nonempty Sha]


def signedArithmeticEndpoint : Prop :=
    let away := cyclotomicAway N A
    let B := fun j => selmerSignedGroup away locInf tate (col j) hloc
    ∀ (hr : 0 < Module.finrank ℤ Wq.Point) (perfect : Function.Surjective tate)
    (hu : u.val * (PowerSeries.X + 1) = 1)
    (pairing : ∀ i (χ : KummerChar (B i)) (x : B i),
      ((PowerSeries.X : PowerSeries ℤ_[p]) • χ) (σ i x) + χ (σ i x) = χ x),
    ∃ _ : Module (PowerSeries ℤ_[p]) (KummerChar (selmerStrictGroup away locInf hloc)),
    signedRowDirectionFrob Wq p a J col away locInf hloc tate hz σ ξ Sha hp ha perfect hr
end
local notation "G" => (Ω ≃ₐ[ℚ] Ω)
set_option maxRecDepth 16000
set_option maxHeartbeats 45000000 in
theorem signed_row_direction_arithmetic_strict {p : ℕ} [Fact p.Prime] (hp : 2 < p) (a : ℤ) (ha : (p : ℤ) ∣ a)
    [DecidableEq Ω] (Wq : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ Wq.Point]
    [TopologicalSpace (Point (Wq.baseChange Ω))] [DiscreteTopology (Point (Wq.baseChange Ω))]
    (variety : AbelianVariety ℚ) (t : geometricPointComparison variety Wq)
    (milne : variety.MilneFiniteFlat) (embAt : Ω →ₐ[ℚ] rationalLocalClosure (some ⟨p,Fact.out⟩))
    (tp : variety.pointsOver (AlgebraicClosure ℚ_[p]) ≃+ Point (Wq.baseChange (AlgebraicClosure ℚ_[p]))) :
    let pl := localDataAt (some ⟨p,Fact.out⟩) embAt
    let E := Point (Wq.baseChange Ω)
    let M := ↥(galoisPrimary p E)
    letI := weierstrassAction Wq Ω
    letI : DistribMulAction G M := galoisPrimaryAction p E G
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

    , signedArithmeticEndpoint N (selmerAwayGroup N vₚ pl.res
      (fun v => (placeInc v).comp (galoisPrimary p E).subtype)) locInf tate col hloc.1
        u Wq a hp ha hloc.2 σ ξ A := by
  intro pl E M V J W Δ _ _ _ _ layers N hd hclosed hN vₚ localZero
  intro L placePoint placeInc S A col _ _ _ _ act res hinj fixed c₀ gen order generate trace_c pair specialize
  intro D _ _ inc red reductionExact hcard integral onFormal
  intro away Vp tower ht hres fix div U up locInf resK V₀
  intro down proj f adj compat cor base basePair adjBase compatBase kummerBase tate closedTower hloc B
  intro gammaLocal u invariant equiv finiteCov towerGenerator cov σ _ _ _ _ _ _ ξ lenS zeroOfNonTorsion
  letI := weierstrassAction Wq Ω
  letI : DistribMulAction G M := galoisPrimaryAction p E G
  letI := galoisPointContinuous Wq Ω
  letI := galoisPrimary_continuous p (Point (Wq.baseChange Ω)) G
  letI : N.Normal := cyclotomicInfinity_normal p
  letI := kummerLocalAction Wq (rationalLocalAction vₚ)
  letI : ∀ v, DistribMulAction (rationalLocalGroup v) (kummerLocalPoints Wq (rationalLocalClosure v)) :=
    fun v => kummerLocalAction Wq (rationalLocalAction v)
  letI : TopologicalSpace Vp := ⊥
  letI : DiscreteTopology Vp := ⟨rfl⟩
  letI := localPointContinuous Wq vₚ
  letI : ∀ n, (tower n).Normal := fun n => by
    change ((cyclotomicLayer p n).comap (pl.res vₚ)).Normal
    infer_instance

  unfold signedArithmeticEndpoint
  intro away' B' hr perfect hu pairing
  letI : CompactSpace N := by
    apply isCompact_iff_compactSpace.mp
    exact (show IsClosed (N : Set G) by
      rw [hN,Subgroup.coe_iInf]
      exact isClosed_iInter hclosed).isCompact
  have ct : continuousTateAction p tate :=
    unified_actual_tate tower closedTower gammaLocal up down proj f adj compat u hu finiteCov
  have hb : ∀ i, continuousDualAction p (B i) (cyclotomicConj N M towerGenerator) := by
    intro i
    refine unified_actual_dual N towerGenerator (fun x : M => ?_) (B i) ?_ (σ i)
      (fun _ => rfl) (pairing i)
    · obtain ⟨k,hk⟩ := x.property
      exact ⟨k,Subtype.ext hk⟩
    · intro b
      obtain ⟨c,hc,he⟩ := b.property
      exact ⟨c,hc.1.1,he⟩
  have run : signedActualStrict N (selmerAwayGroup N vₚ pl.res
      (fun v => (placeInc v).comp (galoisPrimary p E).subtype)) locInf tate col hloc.1
        towerGenerator u Wq a hp ha hloc.2 σ ξ A := by
    refine signedActualStrict.mk (M := M) (N := N) (A := selmerAwayGroup N vₚ pl.res (fun v => (placeInc v).comp (galoisPrimary p E).subtype)) (locInf := locInf) (tate := tate) (col := col) (hloc := hloc.1) (gammaG := towerGenerator) (u := u) (Wq := Wq) (a := a) (hp := hp) (ha := ha) (hz := hloc.2) (σ := σ) (ξ := ξ) (Sha := A) cov ?_
    refine signedRowContinuousDirection.intro N
      (selmerAwayGroup N vₚ pl.res (fun v => (placeInc v).comp (galoisPrimary p E).subtype))
      locInf tate col hloc.1 towerGenerator u cov Wq a hp ha hloc.2 σ ξ A (fun _ _ => rfl) ?_
    intro pairing
    unfold signedArithmetic
    intro strictS strictB strictN strictInc strictLoc instStrict perfect hr
    refine signedArithmetic.intro Wq p a J col away locInf hloc.1 tate hloc.2 σ ξ A hp ha ?_ perfect hr
    refine signedClaimOfControl hp ha col (B := fun i => ↥(B i)) σ ξ A (Module.finrank ℤ Wq.Point) lenS ?_
    intro i h
    have orbit := converse_orbit hp a ha (fun g => act g c₀) (res gen) generate trace_c
    haveI : Module.Finite (PowerSeries ℤ_[p]) (KummerChar (B i)) :=
      converse_finite_at_rank (lenS i) (zeroOfNonTorsion i) h
    letI : N.Normal := cyclotomicInfinity_normal p
    let localImage := kummerRationalLocalImage p pl layers
    have hinc := kummerRationalLocalImage_le p pl layers
    have hzero := kummerRationalHZero p Wq pl layers (fun i y hy => localZero i y
      (fun g hg => hy ⟨g,cyclotomic_local_mem p pl vₚ i g hg⟩))
    letI : TopologicalSpace Vp := ⊥
    letI : DiscreteTopology Vp := ⟨rfl⟩
    letI : ∀ v, DistribMulAction (rationalLocalGroup v) (kummerLocalPoints Wq (rationalLocalClosure v)) :=
      fun v => kummerLocalAction Wq (rationalLocalAction v)
    letI := localPointContinuous Wq vₚ
    letI := weierstrassAction Wq Ω
    letI := galoisPrimaryAction p E G
    haveI := galoisPointContinuous Wq Ω
    haveI := galoisPrimary_continuous p (Point (Wq.baseChange Ω)) G
    have hk := selmer_base_pair p proj f resK integral (kummerLayerBaseRestriction p tower Vp)
      (kummerLayerRes p (fun _ => (⊤ : Subgroup (rationalLocalGroup vₚ))) placePoint fix div)
      cor base basePair (fun n x => (kummerLayerBase_res p tower placePoint fix div n x).symm)
      adjBase compatBase kummerBase
    have ha' := kummerAllAway p Wq pl N vₚ
    refine selmer_rational_tower_row hp a ha Wq variety t milne pl tp N layers localImage hd
      hclosed hN hinc hzero B i (σ i) towerGenerator (fun _ _ => rfl) col act res hinj fixed c₀ gen order orbit
      trace_c pair (specialize i) inc red reductionExact hcard integral onFormal (fun b => b ∈ away)
      (pl.continuous_res vₚ) down proj f adj compat hk ha'.2 ?_ ξ lenS zeroOfNonTorsion (pairing i) h
    intro b hb he hw hh
    exact (selmerSignedGroup_layers away (col i) up proj f locInf hloc.1 tate
      (selmerSignedPairing p up down proj f adj compat).choose_spec ha'.1 hloc.2 b).mpr
      ⟨hb,he,hw,hh⟩
  exact run.2 hr perfect hu ct hb
#print axioms signed_row_direction_arithmetic_strict
end Q484.Signed
