import Q484.HeightFull.RankArchGeneratedRecover
import Q484.HeightFull.RankArchGeneratedActualPlaces
import Q484.HeightFull.RankArchGeneratedJoinLocal
import Q484.HeightFull.RankArchGeneratedUnit
open Q484.Mixed
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open Q484.Crystal Q484.Height Q484.Height.MarkedUnit Q484.HeightGrid Q484.HeightDisk PowerSeries
open Q484.Main Q484.HeightComplex Q484.CrystalFull
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency true
open Q484.Height.ComplexFactor Q484.JointCrystal Q484.Height.SigmaPeriods
open Q484.Scales Q484.Signed Q484.Signed.Direct Q484.Readout Q484.Division Q484.Upper Q484.FourierCut
variable {I : Type} [LinearOrder I] [Fintype I] {d : ℕ}

open Filter Q484.Curve WeierstrassCurve.Projective
set_option autoImplicit false
set_option pp.proofs false
open IsDedekindDomain Q484.Height.IntegralTorus Q484.CompareFull.Split
open scoped NumberField
theorem rankArchGeneratedSite (perm : Fin d ≃ Col I (PairIndex I)) :
    ∀ᶠ m : ℕ in atTop, ∀ level : ℕ, 1 ≤ level → ∀ [NeZero (m^level)],
    let N := m^level
    let LabelsG := Multiplicative (Fin d → ZMod N)
    ∀ {K F L J : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field F] [NumberField F]
      [Algebra K F] [NontriviallyNormedField L] [CharZero L]
      [CompleteSpace L] [IsUltrametricDist L] [Field J] [Algebra K J] [Algebra F J] [IsScalarTower K F J] [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    (V : ManyNodeVectorModel K)
    (B : WeierstrassCurve.Affine ℤ),
    let g₂ := algebraMap ℚ K ((B.c₄ : ℚ)/12)
    let g₃ := algebraMap ℚ K ((B.c₆ : ℚ)/216)
    let M₀ := WeierstrassCurve.map B (Int.castRingHom F)
    let B₀ := WeierstrassCurve.map B (Int.castRingHom ℚ)
    ∀ (model : MarkedArchClassical V.E V.e V.s V.c g₂)
    [IsClosedImmersion V.e]
    [(markedShort g₂ g₃).IsElliptic]
    (φ₀ : V.A.points →+ (markedShort g₂ g₃).Point) (inj₀ : Function.Injective φ₀)
    (compat₀ : ∀ z x y h, φ₀ z = .some x y h →
      ∃ hy : (markedSelfEquiv V.A.variety z).toMul.left (⊥ : PrimeSpectrum K) ∈ V.e ⁻¹ᵁ U K 2,
        pivotRatios V.e 2 (markedSelfEquiv V.A.variety z) hy = ![x,y,1])
    (φ : V.A.pointsOver F ≃+ ((markedShort g₂ g₃).baseChange F).Point)
    (compat : ∀ z x y h, φ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ V.e ⁻¹ᵁ U K 2, pivotRatios V.e 2 z hy = ![x,y,1])
    (τ : F →ₐ[K] ℂ) (deg : V.E.degree = 1) (hc : V.c ≠ 0)
    (hs₀ : ∀ i, V.s i ≫ V.E.projection = standardMap V.A V.e i)
    (lg : ((markedShort g₂ g₃).baseChange F).Point → ℂ)
    (law : ∀ a, model.projC (lg a) = restrictPoints V.A.variety (changeArrow τ) (φ.symm a))
    (D : SigmaExtension ((markedShort g₂ g₃).baseChange F).Point F)
    (sur : Function.Surjective φ₀) (hB : B.Δ ≠ 0) (P : I → B₀.toAffine.Point)
    (freeP : LinearIndependent ℤ P) (n₀ : ℕ) (hn₀ : 0 < n₀),
    let points := fun i => rankFrameImage B hB K (n₀ • P i)
    let b := fun i => V.A.extend F (Function.surjInv sur (points i))
    ∀ {G₀ : Over (Spec (.of K))} [GrpObj G₀] [IsCommMonObj G₀]
    {T₀ : PairIndex I → Over (Spec (.of K))} [∀ j, GrpObj (T₀ j)] [∀ j, IsCommMonObj (T₀ j)]
    (π₁ : ∀ j, T₀ j ⟶ V.A.variety) [∀ j, IsMonHom (π₁ j)]
    (pr : ∀ j, G₀ ⟶ T₀ j) [∀ j, IsMonHom (pr j)] (Rstar : schemePoints G₀ (Over.mk (𝟙 (Spec (.of K)))))
    (models : ∀ j, ActionMilneModel (C:=V.A) (π₁ j) V.e (restrictPoints V.A.variety (fieldPointArrow K ℂ)
      (Function.surjInv sur (points j.val.2))))
,
    let G := fieldRows G₀ F
    let T := fun j => fieldRows (T₀ j) F
    let P₀ := restrictPoints G₀ (fieldPointArrow K F) Rstar
    let liftT := fun j => mapFieldPoints (L:=F) (pr j)
    ∀ (p : ∀ j, T j →+ (V.A.pointsOver F)) (κ : ∀ j, (p j).ker ≃+ Additive Fˣ)
    (S : ∀ j, (V.A.pointsOver F) → T j) (hs : ∀ j x, p j (S j x) = x)
    (hμ : ∀ j u v, κ j ⟨S j u + S j v - S j (u+v), by
      change p j _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ u) (φ v) (φ (b j.val.2)))
    (Q₀ : G) (hQ₀ : N • Q₀ = P₀)
    (π₀ : I → G →+ V.A.pointsOver F)
    (pf : ∀ j x, p j (liftT j x) = π₀ j.val.1 x)
    (coords : killedBy N (V.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (c : killedBy N G ≃+ TorsionCoords I N) (root : ZMod N ≃+ killedBy N (Additive Fˣ))
    (newRow : ∀ x, (c x).1 = coordinateKilledBy N I coords (torsionProjection N (AddMonoidHom.pi π₀) x))
    (colT : ∀ x, (c x).1 = 0 → ∀ i (j : upperMarks i), liftT ⟨(i,j.val),j.property⟩ x.val =
      ((κ ⟨(i,j.val),j.property⟩).symm (root ((c x).2 ⟨(i,j.val),j.property⟩)).val).val),
    let U₁ := AddSubgroup.zmultiples Q₀ ⊔ killedBy N G
    let Q : U₁ := ⟨Q₀,le_sup_left (a:=AddSubgroup.zmultiples Q₀) (b:=killedBy N G)
      (AddSubgroup.mem_zmultiples_iff.mpr ⟨1,one_smul ℤ Q₀⟩)⟩
    let R := N • Q
    let π := fun i => (π₀ i).comp U₁.subtype
    let basis := (rankStopSectionTorsion N Q₀).trans c
    let fT := fun j => (liftT j).comp U₁.subtype
    ∀ (h : I → U₁ →+ V.E.ambientPoints F)
    (proj : ∀ i x, V.E.project _ (h i x) = π₀ i x.val)
    (free : ∀ i (m : ℤ), m • π₀ i P₀ = 0 → m = 0),
    let pv := AddMonoidHom.pi h
    ∀ (he₀ : V.e ≫ projection (Fin 3) K = V.A.variety.hom) (l₁ l₂ : K)
    (image : Set.range V.e = ↑(vectorCubicSet l₁ l₂))
    (realize : ∀ a b c, τ ((D.μ a b c).toMul : F) = sigmaMultiply model.S (lg a) (lg b) (lg c))
    (mark : ∀ i, φ (b i) ≠ 0)
    (Λ : PeriodPair) (ex : model.X = Λ.weierstrassP) (ey : model.Y = Λ.derivWeierstrassP)
    (zero : ∀ w ∈ Λ.lattice, model.S w = 0)
    (dz : ∀ w, model.S w ≠ 0 → HasDerivAt model.ζ (-Λ.weierstrassP w) w)
    (hf₂ : algebraMap K ℂ g₂ = Λ.g₂) (hf₃ : algebraMap K ℂ g₃ = Λ.g₃)
    (prime : ℕ) [hp : Fact prime.Prime] [NormedAlgebra ℚ_[prime] L]

    (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})] [(Ideal.span {(prime : ℤ)}).IsMaximal]
    [M₀.IsElliptic] [((markedShort g₂ g₃).baseChange F).IsElliptic]
    (rational : ∀ i, φ (b i) = weierstrassBasePoint (markedShort g₂ g₃) F (rankFrameImage B hB K (n₀ • P i)))
    (marked : ∀ i, π₀ i P₀ = b i),
    let Bp := WeierstrassCurve.map B (Int.castRingHom ℚ_[prime])
    ∀ [Bp.IsElliptic] (Wp Tp : PowerSeries ℚ_[prime])
    (hWp : LongWEquation Bp Wp)
    (hTp : PowerSeries.derivative ((PowerSeries.X : PowerSeries ℚ_[prime])*Tp) = PowerSeries.subst ((PowerSeries.X : PowerSeries ℚ_[prime])*Tp) (longField Bp Wp))
    (q : B₀.toAffine.Point →+ ℚ_[prime]) (log : Bp.toAffine.Point →+ ℚ_[prime])
    (same : log.comp (bernardiActualPoint B prime) = q)
    (deep : ∀ X₀ : Bp.toAffine.Point, ‖log (n₀ • X₀)‖ ≤ ((prime:ℝ)^10)⁻¹ ∧ n₀ • X₀ = longGroupPoint Bp Wp Tp (log (n₀ • X₀)))
    (hsP : ∀ i, (markedOrbitS B₀ (n₀ • P i) : ℚ_[prime]) = -2 * longShortX Bp Wp Tp (q (n₀ • P i)) / longShortY Bp Wp Tp (q (n₀ • P i)))
    (hbeta : ∀ i, rankArchTorusSectionBeta V.E V.e V.s V.c V.k (pv R i) = algebraMap K F (-(1 / (markedOrbitS B₀ (n₀ • P i) : K))))
    (R₀ : PowerSeries ℚ_[prime]) (l : ℚ_[prime]ˣ →* Multiplicative ℚ_[prime]),
    let z := fun i => algebraMap ℚ_[prime] L (q (n₀ • P i))
    let t := fun i => algebraMap ℚ_[prime] L (longL Bp Wp Tp (q (n₀ • P i)) - 1 / (-2 * longShortX Bp Wp Tp (q (n₀ • P i)) / longShortY Bp Wp Tp (q (n₀ • P i))))
    let pts := fun i => n₀ • P i
    let tm := fun a => cmZeta ((bernardiCurve B).map (algebraMap ℚ ℚ_[prime])) R₀ (q a) -
      1 / (markedOrbitS B₀ a : ℚ_[prime])
    let sig := bernardiSum (R₀ + PowerSeries.C ((B.b₂ : ℚ_[prime])/12))
    let den := fun a : B₀.toAffine.Point => (Nat.sqrt (bernardiX a).den : ℚ)
    let x := rank63Frame B prime R₀ l q P n₀
    let params := algebraMap ℚ_[prime] L ∘ x
    ∀ (hl₀ : NormalizedLog prime (RingHom.id ℚ_[prime]) l)
    (logp : ℚ_[prime] → ℚ_[prime]) (hlog : logp prime = 0)
    (hmul : ∀ x y : ℚ_[prime], x ≠ 0 → y ≠ 0 → logp (x*y) = logp x + logp y)
    (hexp : ∀ y : ℚ_[prime], ‖y‖ ≤ twistRadius prime → logp (NormedSpace.exp y) = y)
    (Δ : PairIndex I → ℚˣ)
    (hΔ : ∀ j, (Δ j : ℚ) = orbitDRatio pts den j)
    (hΘ : ∀ j, orbitΘ pts q sig j ≠ 0)
    (hχ : ∀ i, cmZeta ((bernardiCurve B).map (algebraMap ℚ ℚ_[prime])) R₀ (q (pts i)) = longL Bp Wp Tp (q (pts i)))
    (hq : ∀ i, q (pts i) ≠ 0)
    (small : ∀ j, ‖x (.inl j)‖ ≤ ((prime:ℝ)^39)⁻¹),
    let gamma := fun j => algebraMap ℚ_[prime] L (logp (((Δ j : ℚ) : ℚ_[prime]) / orbitΘ pts q sig j) + orbitTq pts q tm j)
    ∀ (hR : ∀ i, φ (π₀ i P₀) ≠ 0) (hRb : ∀ j : (PairIndex I), φ (π₀ j.val.1 P₀) + φ (b j.val.2) ≠ 0)
    (pos : 0 < N) (cop : ¬ prime ∣ N)
    [(((markedShort g₂ g₃).baseChange K).baseChange ℂ).IsElliptic]
    (u : V.A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange K).baseChange ℂ).Point)
    (rep : ∀ y : V.A.pointsOver ℂ,
      ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange K).baseChange ℂ),
      tripleToAffine (((markedShort g₂ g₃).baseChange K).baseChange ℂ) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ V.e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ V.e) i hi j)
    (hN : 4 < N * N)
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]

    (n : ℕ)
    (W₁ T₁ : PowerSeries ℚ) (hw₁ : LongWEquation B₀ W₁)
    (flow₁ : PowerSeries.derivative ((PowerSeries.X : PowerSeries ℚ)*T₁) = PowerSeries.subst ((PowerSeries.X : PowerSeries ℚ)*T₁) (longField B₀ W₁))
    (z₀ : I → ℚ) (y₀ : I → K)
    (hc₁ : ∀ i, algebraMap ℚ F (z₀ i) = (markedX (φ (π₀ i P₀)))⁻¹)
    (ht₁ : ∀ i, algebraMap K F (y₀ i) = markedY (φ (π₀ i P₀)))
,
    let series := PowerSeries.map (algebraMap ℚ F) (scalarSeries (longX W₁⁻¹ T₁ B₀.b₂))
    let pair := fun i (k : upperMarks i) => (⟨(i,k.val),k.property⟩ : PairIndex I)
    let base₀ := AddMonoidHom.pi π
    let vec := ManyNodeVectorModel.vector V V coords coords pv
    let ok := manyNodeDoubleRows (n • R) (n • Q) (show N • (n • Q) = n • R by rw [smul_comm]) basis coords coords perm (manyNodeDoubleGood base₀ (fun i (k : upperMarks i) => b k.val))
    let values := manyNodeDoubleRows (n • R) (n • Q) (show N • (n • Q) = n • R by rw [smul_comm])
      basis coords coords perm (rawWindowMoving (markedShort g₂ g₃) base₀ φ vec)
    let tor := manyNodeDoubleRows (n • R) (n • Q) (show N • (n • Q) = n • R by rw [smul_comm])
      basis coords coords perm (rawWindowTorus (markedShort g₂ g₃) (fun i (k : upperMarks i) => b k.val) φ
        (fun r z _ y => hpMarkedTor (J := upperMarks (I := I)) (T := fun i k => T (pair i k))
          (fun i k => p (pair i k)) (fun i k => κ (pair i k))
          (fun i k => S (pair i k)) (fun i k => hs (pair i k))
          (fun i k => fT (pair i k)) r z (fun _ => y)))
    ∀ (sK : PairIndex I → ℚˣ)
    (hsK : ∀ j, (sK j : ℚ) = orbitSmallS pts (markedOrbitS B₀) j)
    (coord : ∀ j, fieldRows (T₀ j) J → J)
    (axis : ∀ j y (t : Jˣ), coord j (y + Additive.ofMul (unitPoint K J Unit
      (fun _ => Additive.ofMul t) ≫ (models j).inc)) = coord j y * (t : J))
    (ker : ∀ j t, ((κ j).symm t).val = Additive.ofMul (unitPoint K F Unit (fun _ => t) ≫ (models j).inc))
    (sectionAt : ∀ j (w : Over.mk (fieldSpecMap K J) ⟶ vectorOpen V.A (models j).Uₐ),
      w ≫ vectorOpenMap V.A (models j).Uₐ = fieldPointArrow K J ≫ (Function.surjInv sur (points j.val.1)).toMul →
      coord j (Additive.ofMul (w ≫ actionMilneSection (models j))) = algebraMap K J (orbitUnitCast K (sK j) : K))
    (chart : ∀ j y (u : Over.mk (fieldSpecMap K F) ⟶ vectorOpen V.A (models j).Uₐ),
        u ≫ vectorOpenMap V.A (models j).Uₐ = y.toMul → S j y = Additive.ofMul (u ≫ actionMilneSection (models j)))
    (ind : LinearIndependent ℤ points)
    (hX : longX Wp⁻¹ Tp Bp.b₂ = (1 : PowerSeries ℚ_[prime]) + (PowerSeries.X : PowerSeries ℚ_[prime])^2 * (R₀ + PowerSeries.C ((B.b₂ : ℚ_[prime])/12)))
    (ht : ∀ j, ‖orbitTq pts q tm j‖ ≤ twistRadius prime)
    (rad : ℝ) (hg : ∀ j, ‖logp (((Δ j : ℚ) : ℚ_[prime]) / orbitΘ pts q sig j) + orbitTq pts q tm j‖ < rad)
    (hr : rad < (prime:ℝ)^(-(1:ℝ)/((prime:ℝ)-1)))
    (σ : ↥(primesOverFinset place (𝓞 F)) → J →+* L)
    (hplace : ∀ v, markedPlace ((σ v).comp (algebraMap F J)) = v.val)
    (base : ∀ v j, σ v (coord j (mapFieldPoints (pr j) (restrictPoints G₀ (fieldPointArrow K J) Rstar))) /
      algebraMap ℚ_[prime] L (((sK j : ℚ) : ℚ_[prime]) * orbitΘ pts q sig j * NormedSpace.exp (-orbitTq pts q tm j)) =
      algebraMap ℚ_[prime] L (NormedSpace.exp (logp (((Δ j : ℚ) : ℚ_[prime]) / orbitΘ pts q sig j) + orbitTq pts q tm j))),
    ∀ (bad : Finset LabelsG) (hb : bad.card * (2 * ⌊smoothR m⌋₊^40) ≤ Fintype.card LabelsG)
    (hgood : ∀ y ∉ bad, ok y.toAdd),
    (∀ y, ok y → ∀ i, base₀ (orbitMarkedPoint (n • Q) basis (y ∘ perm.symm)) i ≠ 0) →
    ∀ v : ↥(primesOverFinset place (𝓞 F)),
    ∃ ρ₁ : receiveField F prime place v →+* L, (∀ a, ‖ρ₁ a‖ = ‖a‖) ∧
    ∃ (keep : LabelsG → Prop) (except : Q484.CompareFull.BoundedFrequency d m → Finset LabelsG),
      (∀ u, (except u).card * ⌊smoothR m⌋₊^40 ≤ Fintype.card LabelsG) ∧
      (∀ u y, y ∉ except u → ok y.toAdd ∧ keep y) ∧
    chosenTowerLocal prime perm (chosenTowerLabel V.E V.e coords) (chosenTowerCoord V.E V.e V.s V.c V.k) root (ρ₁.comp (algebraMap F (receiveField F prime place v))) n params
      (algebraMap ℚ F (B₀.c₄/12)) series (fun j => algebraMap ℚ F (z₀ j)) (algebraMap K F ∘ y₀) (fun a => keep (Multiplicative.ofAdd a)) values tor := by

  filter_upwards [rankArchGeneratedRecover perm] with m run
  intro level hl hn N LabelsG K F L J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V B g₂ g₃ M₀ B₀ model _ _ φ₀ inj₀ compat₀ φ compat τ deg hc hs₀ lg law D
  intro sur hB P freeP n₀ hn₀ points b G₀ _ _ T₀ _ _ π₁ _ pr _ Rstar models G T P₀ liftT
  intro p κ S hs hμ Q₀ hQ₀ π₀ pf coords c root newRow colT U₁ Q R π basis fT h proj free pv he₀ l₁ l₂ image realize
  intro mark Λ ex ey zero dz hf₂ hf₃ prime _ _ place _ _ _ _ _ rational marked Bp _ Wp Tp hWp hTp
  intro q log same deep hsP hbeta R₀ l z t pts tm sig den x params hl₀ logp hlog hmul hexp Δ hΔ hΘ hχ hq small gamma
  intro hR hRb pos cop _ u rep hN _ _ n W₁ T₁ hw₁ flow₁ z₀ y₀ hc₁ ht₁ series pair base₀ vec ok values tor
  intro sK hsK coord axis ker sectionAt chart ind hX ht rad hg hr σ hplace base
  have unit := rankArchGeneratedUnit B hB K pts (rankMultipleFree freeP n₀ hn₀).ne_zero sK hsK
  obtain ⟨smallq,htm⟩ := rankArchGeneratedJoinLocal B prime Wp Tp P n₀ q log same deep hsP R₀ hχ
  have hx (j : PairIndex I) : p j (liftT j P₀) = b j.val.1 := (pf j P₀).trans (marked _)
  refine run level hl V B model φ compat τ deg hc hs₀ lg law D b p κ S hs hμ Q₀ P₀ hQ₀ π₀ liftT pf coords c root newRow colT h proj free
    he₀ l₁ l₂ image realize mark Λ ex ey zero dz hf₂ hf₃ prime place hB P freeP n₀ hn₀ rational marked Wp Tp hWp hTp q log same deep hsP
    hbeta R₀ l hl₀ logp hlog hmul hexp Δ hΔ hΘ hχ hq small hR hRb pos cop u rep hN n W₁ T₁ hw₁ flow₁ z₀ y₀ hc₁ ht₁ ?_
  exact rankArchGeneratedActualPlaces (e:=V.e) (place:=place) g₂ g₃ φ₀ inj₀ compat₀ φ compat sur points sK unit
    π₁ pr Rstar models p κ S hs coord axis ker sectionAt hx chart ind B Wp Tp (R₀ + PowerSeries.C ((B.b₂ : ℚ_[prime])/12))
    hWp hTp hX pts q tm smallq ht logp (fun j => ((Δ j : ℚ) : ℚ_[prime])) rad hg hr W₁ T₁ hw₁ flow₁
    _ htm σ hplace base
#print axioms rankArchGeneratedSite
end Q484.HeightFull
