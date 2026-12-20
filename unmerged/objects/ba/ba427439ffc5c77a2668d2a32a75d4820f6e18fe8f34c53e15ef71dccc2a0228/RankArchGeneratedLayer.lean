import Q484.HeightFull.ChosenTowerWindowGeom
import Q484.HeightFull.RankArchGeneratedPlaneMap
import Q484.HeightFull.RankArchGeneratedWindow
import Q484.HeightFull.RankArchGeneratedBad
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
theorem rankArchGeneratedLayer (perm : Fin d ≃ Col I (PairIndex I)) :
    ∀ᶠ m : ℕ in atTop, ∀ level : ℕ, 1 ≤ level → ∀ [NeZero (m^level)],
    let N := m^level
    let LabelsG := Multiplicative (Fin d → ZMod N)
    ∀ {K F L G : Type} [Field K] [NumberField K] [Algebra K ℂ] [NormedField F] [NumberField F]
      [Algebra K F] [NontriviallyNormedField L] [CharZero L]
      [CompleteSpace L] [IsUltrametricDist L] [AddCommGroup G]
    (V : ManyNodeVectorModel K)
    (g₂ g₃ : K) (model : MarkedArchClassical V.E V.e V.s V.c g₂)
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
    (σ : F →+* L) (mark : ∀ i, φ (b i) ≠ 0)
    (Λ : PeriodPair) (ex : model.X = Λ.weierstrassP) (ey : model.Y = Λ.derivWeierstrassP)
    (zero : ∀ w ∈ Λ.lattice, model.S w = 0)
    (dz : ∀ w, model.S w ≠ 0 → HasDerivAt model.ζ (-Λ.weierstrassP w) w)
    (hf₂ : algebraMap K ℂ g₂ = Λ.g₂) (hf₃ : algebraMap K ℂ g₃ = Λ.g₃)
    (prime : ℕ) [hp : Fact prime.Prime] [NormedAlgebra ℚ_[prime] L]
    (M₀ : WeierstrassCurve F) [M₀.IsElliptic] [((markedShort g₂ g₃).baseChange F).IsElliptic] [(M₀.map σ).IsElliptic] (W Z : PowerSeries L)
    (h1 : ‖(M₀.map σ).a₁‖ ≤ 1) (h2 : ‖(M₀.map σ).a₂‖ ≤ 1) (h3 : ‖(M₀.map σ).a₃‖ ≤ 1)
    (h4 : ‖(M₀.map σ).a₄‖ ≤ 1) (h6 : ‖(M₀.map σ).a₆‖ ≤ 1)
    (hw : LongWEquation (M₀.map σ) W)
    (hflow : PowerSeries.derivative ((PowerSeries.X : PowerSeries L)*Z) = PowerSeries.subst ((PowerSeries.X : PowerSeries L)*Z) (longField (M₀.map σ) W))
    (hg₂ : σ (algebraMap K F g₂) = (M₀.map σ).c₄/12) (hg₃ : σ (algebraMap K F g₃) = (M₀.map σ).c₆/216)
    (z t : I → L)
    (hz : ∀ i, ‖z i‖ ≤ ((prime:ℝ)^6)⁻¹) (ht : ∀ i, ‖t i‖ ≤ ((prime:ℝ)^6)⁻¹)
    (nz₁ : ∀ i, z i ≠ 0)
    (hR : ∀ i, φ (π i R.val) ≠ 0) (hRb : ∀ j : (PairIndex I), φ (π j.val.1 R.val) + φ (b j.val.2) ≠ 0)
    (H : AddSubgroup (M₀.map σ).toAffine.Point) (e : parameterDisk prime L ≃+ H)
    (he : ∀ q : parameterDisk prime L, (e q).val = longGroupPoint (M₀.map σ) W Z q.val)
    (r4 : ((markedShort g₂ g₃).baseChange F).a₄ = -M₀.c₄/48)
    (r6 : ((markedShort g₂ g₃).baseChange F).a₆ = -M₀.c₆/864)
    (s4 : σ ((markedShort g₂ g₃).baseChange F).a₄ = -(M₀.map σ).c₄/48)
    (s6 : σ ((markedShort g₂ g₃).baseChange F).a₆ = -(M₀.map σ).c₆/864)
    (ez : ∀ i, rankArchDiskLong ((markedShort g₂ g₃).baseChange F) σ (M₀.map σ) (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) s4 s6 (φ (π i R.val)) = (e ⟨z i,hz i⟩).val)
    (eq : ∀ i, rankArchDiskLong ((markedShort g₂ g₃).baseChange F) σ (M₀.map σ) (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) s4 s6 (φ (b i)) = (e ⟨z i,hz i⟩).val)
    (value : ∀ i, σ (rankArchTorusSectionBeta V.E V.e V.s V.c V.k (h i R)) = t i - longL (M₀.map σ) W Z (z i))
    (pos : 0 < N) (cop : ¬ prime ∣ N)
    (b₀ : M₀.toAffine.Point → F)
    (law₀ : JetModelSlopeLaw M₀ M₀ (AddEquiv.refl (killedBy N M₀.toAffine.Point)) b₀)
    [(((markedShort g₂ g₃).baseChange K).baseChange ℂ).IsElliptic]
    (u : V.A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange K).baseChange ℂ).Point)
    (rep : ∀ y : V.A.pointsOver ℂ,
      ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange K).baseChange ℂ),
      tripleToAffine (((markedShort g₂ g₃).baseChange K).baseChange ℂ) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ V.e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ V.e) i hi j)
    (size : Nat.card {a : (M₀.map σ).toAffine.Point // N • a = 0} = N^2)
    (root : ZMod N ≃+ killedBy N (Additive Fˣ))
    (axis : ∀ (a : PairIndex I → ZMod N) j, fT j (basis.symm (0,a)).val = ((κ j).symm (root (a j)).val).val)
    (gamma : (PairIndex I) → L)
    (hN : 4 < N * N)
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]

    (n : ℕ) (params : MarkParam I (PairIndex I) → L)
    (series : PowerSeries F) (c₁ t₁ : I → F)
    (ok : (Fin d → ZMod N) → Prop)
    (hz₀ : ∀ i, params (.inl (.inl (i,0))) = z i)
    (ht₀ : ∀ i, params (.inl (.inl (i,1))) = t i)
    (hβ : ∀ i, params (.inr i) = longL (M₀.map σ) W Z (z i))
    (hc₁ : ∀ i, c₁ i = (markedX (φ (π i R.val)))⁻¹)
    (ht₁ : ∀ i, t₁ i = markedY (φ (π i R.val)))
    (hseries : PowerSeries.map σ series = scalarSeries (longX W⁻¹ Z (M₀.map σ).b₂))
    (hparams : ∀ j, ‖params (.inl j)‖ ≤ ((prime:ℝ)^39)⁻¹)
    (hg : ∀ j, ‖gamma j‖ < (prime:ℝ)^(-(1:ℝ)/((prime:ℝ)-1)))
    (hgamma : ∀ j, params (.inl (.inr j)) = gamma j)
    (bad : Finset LabelsG) (hb : bad.card * (2 * ⌊smoothR m⌋₊^40) ≤ Fintype.card LabelsG)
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
    let M := longX W⁻¹ Z (M₀.map σ).b₂
    ∀ (base : ∀ j : (PairIndex I),
      let x := z j.val.1
      let q := z j.val.2
      σ (ρ j R.val) / (σ (scale j.val.2) * ((x+q)*hValue (sigmaSeries M) (x+q)) /
        (x*hValue (sigmaSeries M) x*(q*hValue (sigmaSeries M) q))*NormedSpace.exp (-t j.val.1*q)) =
        NormedSpace.exp (gamma j)),
    ∃ (keep : LabelsG → Prop) (except : Q484.CompareFull.BoundedFrequency d m → Finset LabelsG),
      (∀ u, (except u).card * ⌊smoothR m⌋₊^40 ≤ Fintype.card LabelsG) ∧
      (∀ u y, y ∉ except u → ok y.toAdd ∧ keep y) ∧
    chosenTowerLocal prime perm (chosenTowerLabel V.E V.e coords) (chosenTowerCoord V.E V.e V.s V.c V.k) root σ n params
      (algebraMap K F g₂) series c₁ t₁ (fun a => keep (Multiplicative.ofAdd a)) values tor := by
  filter_upwards [rankArchGeneratedBad perm] with m short
  intro level hl hn N LabelsG K F L G _ _ _ _ _ _ _ _ _ _ _ V g₂ g₃ model _ φ compat τ deg hc hs₀ lg law D b T _
  intro p κ S hs hμ Q π fT pf coords basis hbetti R h pv agree proj hQ free killV he₀ l₁ l₂ image realize σ
  intro mark Λ ex ey zero dz hf₂ hf₃ prime _ _ M₀ _ _ _ W Z h1 h2 h3 h4 h6 hw hflow hg₂ hg₃ z t hz ht nz₁ hR hRb
  intro H e he r4 r6 s4 s6 ez eq value pos cop b₀ law₀ _ u rep size root axis gamma hN _ _
  intro n params series c₁ t₁ ok hz₀ ht₀ hβ hc₁ ht₁ hseries hparams hg hgamma bad hb hgood
  intro pair base₀ vec values tor scale ρ M base
  obtain ⟨keep,exc,hc₀,good,hkeep,nz⟩ := short level hl g₂ g₃ φ Q π coords basis hbetti R hQ σ prime M₀
    z hz H e s4 s6 ez cop size n ok bad hb hgood
  refine ⟨keep,exc,hc₀,good,?_⟩
  obtain ⟨disc,simple,u₀,aff,zeroes,onto⟩ := rankArchGeneratedPlaneMap V.E V.e V.s V.c g₂ g₃ model u rep Λ ex ey τ
  let C₀ := (((markedShort g₂ g₃).baseChange F).map τ.toRingHom)
  have d1 : C₀.a₁ = 0 := (congrArg τ (show ((markedShort g₂ g₃).baseChange F).a₁ = 0 from map_zero (algebraMap K F))).trans (map_zero τ)
  have d2 : C₀.a₂ = 0 := (congrArg τ (show ((markedShort g₂ g₃).baseChange F).a₂ = 0 from map_zero (algebraMap K F))).trans (map_zero τ)
  have d3 : C₀.a₃ = 0 := (congrArg τ (show ((markedShort g₂ g₃).baseChange F).a₃ = 0 from map_zero (algebraMap K F))).trans (map_zero τ)
  refine rankArchGeneratedWindow V.E V.e V.s V.c g₂ g₃ model φ compat τ V.k deg hc hs₀ lg law D b
    p κ S hs hμ Q π fT pf coords basis hbetti R h proj hQ free killV he₀ l₁ l₂ image realize σ
    mark Λ ex ey zero dz hf₂ hf₃ prime M₀ W Z h1 h2 h3 h4 h6 hw hflow hg₂ hg₃ z t hz ht nz₁ hR hRb
    H e he r4 r6 s4 s6 ez eq value pos cop b₀ law₀ C₀ u₀ aff d1 d2 d3 size root axis gamma hN
    perm n params series c₁ t₁ (fun a => keep (Multiplicative.ofAdd a)) values hseries hparams hg hgamma base nz ?_
  exact chosenTowerWindowGeom V g₂ g₃ model φ compat τ deg hc hs₀ Q base₀ pv coords basis hbetti R h agree proj
    hQ free killV he₀ l₁ l₂ image σ prime M₀ W Z h1 h2 h3 h4 h6 hw hflow hg₂ z t hz ht H e he r4 r6 s4 s6
    ez value pos cop b₀ law₀ root perm n params hparams hz₀ ht₀ (fun i => by rw [hβ]; exact value i)
    nz₁ hR hg₃ Λ disc simple zero dz hf₂ hf₃ u₀ aff zeroes onto series c₁ t₁ hc₁ ht₁
    (fun a => keep (Multiplicative.ofAdd a)) lg (rankArchGeneratedSigma V.E V.e V.s V.c g₂ g₃ model φ compat τ lg law) ex ey (fun a ha => nz (Multiplicative.ofAdd a) ha)
#print axioms rankArchGeneratedLayer
end Q484.HeightFull
