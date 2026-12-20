import Q484.HeightFull.RankArchGeneratedRational
import Q484.HeightFull.RankArchGeneratedFrameMap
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
open IsDedekindDomain
open scoped NumberField
theorem rankArchGeneratedSampleRows (perm : Fin d ≃ Col I (PairIndex I)) :
    ∀ᶠ m : ℕ in atTop, ∀ level : ℕ, 1 ≤ level → ∀ [NeZero (m^level)],
    let N := m^level
    let LabelsG := Multiplicative (Fin d → ZMod N)
    ∀ {K F L G : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field F] [NumberField F]
      [Algebra K F] [NontriviallyNormedField L] [CharZero L]
      [CompleteSpace L] [IsUltrametricDist L] [AddCommGroup G]
    (V : ManyNodeVectorModel K)
    (B : WeierstrassCurve.Affine ℤ),
    let g₂ := algebraMap ℚ K ((B.c₄ : ℚ)/12)
    let g₃ := algebraMap ℚ K ((B.c₆ : ℚ)/216)
    let M₀ := WeierstrassCurve.map B (Int.castRingHom F)
    let B₀ := WeierstrassCurve.map B (Int.castRingHom ℚ)
    ∀ (model : MarkedArchClassical V.E V.e V.s V.c g₂)
    [IsClosedImmersion V.e]
    (φ : V.A.pointsOver F ≃+ ((markedShort g₂ g₃).baseChange F).Point)
    (compat : ∀ z x y h, φ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ V.e ⁻¹ᵁ U K 2, pivotRatios V.e 2 z hy = ![x,y,1])
    (τ : F →ₐ[K] ℂ) (deg : V.E.degree = 1) (hc : V.c ≠ 0)
    (hs₀ : ∀ i, V.s i ≫ V.E.projection = standardMap V.A V.e i)
    (lg : ((markedShort g₂ g₃).baseChange F).Point → ℂ)
    (law : ∀ a, model.projC (lg a) = restrictPoints V.A.variety (changeArrow τ) (φ.symm a))
    (D : SigmaExtension ((markedShort g₂ g₃).baseChange F).Point F)
    (b : I → (V.A.pointsOver F)) {T : (PairIndex I) → Type} [∀ j, AddCommGroup (T j)]
    (p : ∀ j, T j →+ (V.A.pointsOver F)) (κ : ∀ j, (p j).ker ≃+ Additive Fˣ)
    (S : ∀ j, (V.A.pointsOver F) → T j) (hs : ∀ j x, p j (S j x) = x)
    (hμ : ∀ j u v, κ j ⟨S j u + S j v - S j (u+v), by
      change p j _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ u) (φ v) (φ (b j.val.2)))
    (Q : G) (π : I → G →+ (V.A.pointsOver F)) (fT : ∀ j, G →+ T j) (pf : ∀ j x, p j (fT j x) = π j.val.1 x)
    (coords : killedBy N (V.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (basis : killedBy N G ≃+ TorsionCoords I N)
    (hbetti : ∀ a i, π i (basis.symm a).val = (coords.symm (a.1 i)).val)
    (R : ↥(AddSubgroup.zmultiples Q ⊔ killedBy N G))
    (h : I → ↥(AddSubgroup.zmultiples Q ⊔ killedBy N G) →+ V.E.ambientPoints F)
    (pv : G →+ (I → V.E.ambientPoints F)) (agree : ∀ i x, h i x = pv x.val i)
    (proj : ∀ i r, V.E.project _ (h i r) = π i r.val)
    (hQ : N • Q = R.val) (free : ∀ i (m : ℤ), m • π i R.val = 0 → m = 0)
    (killV : ∀ i x, N • x = 0 → π i x.val = 0 → h i x = 0)
    (he₀ : V.e ≫ projection (Fin 3) K = V.A.variety.hom) (l₁ l₂ : K)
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
    (hB : B.Δ ≠ 0) (P : I → B₀.toAffine.Point) (freeP : LinearIndependent ℤ P)
    (n₀ : ℕ) (hn₀ : 0 < n₀)
    (rational : ∀ i, φ (b i) = weierstrassBasePoint (markedShort g₂ g₃) F (rankFrameImage B hB K (n₀ • P i)))
    (marked : ∀ i, π i R.val = b i),
    let Bp := WeierstrassCurve.map B (Int.castRingHom ℚ_[prime])
    ∀ [Bp.IsElliptic] (Wp Tp : PowerSeries ℚ_[prime])
    (hWp : LongWEquation Bp Wp)
    (hTp : PowerSeries.derivative ((PowerSeries.X : PowerSeries ℚ_[prime])*Tp) = PowerSeries.subst ((PowerSeries.X : PowerSeries ℚ_[prime])*Tp) (longField Bp Wp))
    (q : B₀.toAffine.Point →+ ℚ_[prime]) (log : Bp.toAffine.Point →+ ℚ_[prime])
    (same : log.comp (bernardiActualPoint B prime) = q)
    (deep : ∀ X₀ : Bp.toAffine.Point, ‖log (n₀ • X₀)‖ ≤ ((prime:ℝ)^10)⁻¹ ∧ n₀ • X₀ = longGroupPoint Bp Wp Tp (log (n₀ • X₀)))
    (hsP : ∀ i, (markedOrbitS B₀ (n₀ • P i) : ℚ_[prime]) = -2 * longShortX Bp Wp Tp (q (n₀ • P i)) / longShortY Bp Wp Tp (q (n₀ • P i)))
    (hbeta : ∀ i, rankArchTorusSectionBeta V.E V.e V.s V.c V.k (h i R) = -(1 / (markedOrbitS B₀ (n₀ • P i) : F)))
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
    ∀ (hR : ∀ i, φ (π i R.val) ≠ 0) (hRb : ∀ j : (PairIndex I), φ (π j.val.1 R.val) + φ (b j.val.2) ≠ 0)
    (pos : 0 < N) (cop : ¬ prime ∣ N)
    [(((markedShort g₂ g₃).baseChange K).baseChange ℂ).IsElliptic]
    (u : V.A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange K).baseChange ℂ).Point)
    (rep : ∀ y : V.A.pointsOver ℂ,
      ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange K).baseChange ℂ),
      tripleToAffine (((markedShort g₂ g₃).baseChange K).baseChange ℂ) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ V.e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ V.e) i hi j)
    (root : ZMod N ≃+ killedBy N (Additive Fˣ))
    (axis : ∀ (a : PairIndex I → ZMod N) j, fT j (basis.symm (0,a)).val = ((κ j).symm (root (a j)).val).val)
    (hN : 4 < N * N)
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]

    (n : ℕ)
    (W₁ T₁ : PowerSeries ℚ) (hw₁ : LongWEquation B₀ W₁)
    (flow₁ : PowerSeries.derivative ((PowerSeries.X : PowerSeries ℚ)*T₁) = PowerSeries.subst ((PowerSeries.X : PowerSeries ℚ)*T₁) (longField B₀ W₁))
    (c₁ t₁ : I → F)
    (ok : (Fin d → ZMod N) → Prop)
    (hc₁ : ∀ i, c₁ i = (markedX (φ (π i R.val)))⁻¹)
    (ht₁ : ∀ i, t₁ i = markedY (φ (π i R.val)))
    (hg : ∀ j, ‖gamma j‖ < (prime:ℝ)^(-(1:ℝ)/((prime:ℝ)-1)))
    , ∀ (bad : Finset LabelsG) (hb : bad.card * (2 * ⌊smoothR m⌋₊^40) ≤ Fintype.card LabelsG)
    (hgood : ∀ y ∉ bad, ok y.toAdd),
    let pair := fun i (k : upperMarks i) => (⟨(i,k.val),k.property⟩ : PairIndex I)
    let base₀ := AddMonoidHom.pi π
    let vec := ManyNodeVectorModel.vector V V coords coords pv
    let values := manyNodeDoubleRows (n • R.val) (n • Q) (show N • (n • Q) = n • R.val by rw [smul_comm,hQ])
      basis coords coords perm (rawWindowMoving (markedShort g₂ g₃) base₀ φ vec)
    let tor := manyNodeDoubleRows (n • R.val) (n • Q) (show N • (n • Q) = n • R.val by rw [smul_comm,hQ])
      basis coords coords perm (rawWindowTorus (markedShort g₂ g₃) (fun i (k : upperMarks i) => b k.val) φ
        (fun r z _ y => hpMarkedTor (J := upperMarks (I := I)) (T := fun i k => T (pair i k))
          (fun i k => p (pair i k)) (fun i k => κ (pair i k))
          (fun i k => S (pair i k)) (fun i k => hs (pair i k))
          (fun i k => fT (pair i k)) r z (fun _ => y)))
    let scale := fun i => -2*markedX (φ (b i))/markedY (φ (b i))
    let ρ := fun j : (PairIndex I) => fun x : G => scale j.val.2 * (markedCoordinate (p j) (κ j) (S j) (hs j) (fT j x) : F)


    ∀ v : ↥(primesOverFinset place (𝓞 F)),
    ∀ ρ₀ : receiveField F prime place v →+* L, (∀ a, ‖ρ₀ a‖ = ‖a‖) →
    let σ := ρ₀.comp (algebraMap F (receiveField F prime place v))
    let W := PowerSeries.map (algebraMap ℚ L) W₁
    let Z := PowerSeries.map (algebraMap ℚ L) T₁
    let series := PowerSeries.map (algebraMap ℚ F) (scalarSeries (longX W₁⁻¹ T₁ B₀.b₂))
    ∀ [inst : (M₀.map σ).IsElliptic]
    (size : Nat.card {a : (M₀.map σ).toAffine.Point // N • a = 0} = N^2)
    , let M := longX W⁻¹ Z (M₀.map σ).b₂
    ∀ (base : ∀ j : (PairIndex I),
      let x := z j.val.1
      let q := z j.val.2
      σ (ρ j R.val) / (σ (scale j.val.2) * ((x+q)*hValue (sigmaSeries M) (x+q)) /
        (x*hValue (sigmaSeries M) x*(q*hValue (sigmaSeries M) q))*NormedSpace.exp (-t j.val.1*q)) =
        NormedSpace.exp (gamma j)),
    ∃ ρ₁ : receiveField F prime place v →+* L, (∀ a, ‖ρ₁ a‖ = ‖a‖) ∧
    ∃ (keep : LabelsG → Prop) (except : Q484.CompareFull.BoundedFrequency d m → Finset LabelsG),
      (∀ u, (except u).card * ⌊smoothR m⌋₊^40 ≤ Fintype.card LabelsG) ∧
      (∀ u y, y ∉ except u → ok y.toAdd ∧ keep y) ∧
    chosenTowerLocal prime perm (chosenTowerLabel V.E V.e coords) (chosenTowerCoord V.E V.e V.s V.c V.k) root (ρ₁.comp (algebraMap F (receiveField F prime place v))) n params
      (algebraMap K F g₂) series c₁ t₁ (fun a => keep (Multiplicative.ofAdd a)) values tor := by

  filter_upwards [rankArchGeneratedRational perm] with m run
  intro level hl hn N LabelsG K F L G _ _ _ _ _ _ _ _ _ _ _ V B g₂ g₃ M₀ B₀ model _ φ compat τ deg hc hs₀ lg law D b T _
  intro p κ S hs hμ Q π fT pf coords basis hbetti R h pv agree proj hQ free killV he₀ l₁ l₂ image realize
  intro mark Λ ex ey zero dz hf₂ hf₃ prime _ _ place _ _ _ _ _ hB P freeP n₀ hn₀ rational marked Bp _ Wp Tp hWp hTp
  intro q log same deep hsP hbeta R₀ l z t pts tm sig den x params hl₀ logp hlog hmul hexp Δ hΔ hΘ hχ hq small gamma
  intro hR hRb pos cop _ u rep root axis hN _ _ n W₁ T₁ hw₁ flow₁ c₁ t₁ ok hc₁ ht₁ hg
  have frame (j) : params j = algebraMap ℚ_[prime] L (rank63Frame B prime R₀ l q P n₀ j) := rfl
  obtain ⟨hz₀,htm,hgamma⟩ := rankArchGeneratedFrameMap B prime R₀ l hl₀ q P n₀ logp hlog hmul hexp Δ hΔ hΘ L params frame
  have ht₀ (i : I) : params (.inl (.inl (i,1))) = t i := by
    rw [htm i]
    change algebraMap ℚ_[prime] L (cmZeta ((bernardiCurve B).map (algebraMap ℚ ℚ_[prime])) R₀ (q (pts i)) - 1 / (markedOrbitS B₀ (pts i) : ℚ_[prime])) = _
    rw [hχ i]
    unfold pts
    rw [hsP i]
  have hparams (j) : ‖params (.inl j)‖ ≤ ((prime:ℝ)^39)⁻¹ := by
    simpa only [params,Function.comp_apply,norm_algebraMap'] using small j
  have hle : 1 ≤ (prime:ℝ) := by exact_mod_cast (Fact.out : Nat.Prime prime).one_le
  have bound (i : I) (a : Fin 2) : ‖params (.inl (.inl (i,a)))‖ ≤ ((prime:ℝ)^6)⁻¹ :=
    (hparams _).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hle (by decide)))
  have hz (i : I) : ‖z i‖ ≤ ((prime:ℝ)^6)⁻¹ := by rw [← show params (.inl (.inl (i,0))) = z i from hz₀ i]; exact bound i 0
  have ht (i : I) : ‖t i‖ ≤ ((prime:ℝ)^6)⁻¹ := by rw [← ht₀ i]; exact bound i 1
  have nz₁ (i : I) : z i ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ_[prime] L).injective).mpr (hq i)
  exact run level hl V B model φ compat τ deg hc hs₀ lg law D b p κ S hs hμ Q π fT pf coords basis hbetti
    R h pv agree proj hQ free killV he₀ l₁ l₂ image realize mark Λ ex ey zero dz hf₂ hf₃ prime place
    hB P freeP n₀ hn₀ rational marked Wp Tp hWp hTp q log same deep hsP hbeta R₀ l hz ht nz₁ hR hRb pos cop
    u rep root axis gamma hN n params W₁ T₁ hw₁ flow₁ c₁ t₁ ok frame hz₀ ht₀ hc₁ ht₁ hparams hg hgamma
#print axioms rankArchGeneratedSampleRows
end Q484.HeightFull
