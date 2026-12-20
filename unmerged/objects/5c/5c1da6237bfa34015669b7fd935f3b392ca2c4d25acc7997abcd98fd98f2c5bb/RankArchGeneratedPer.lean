import Q484.HeightFull.RankArchGeneratedWindow
import Q484.HeightFull.RankArchGeneratedUTor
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

open Filter
set_option autoImplicit false
set_option pp.proofs false
theorem rankArchGeneratedPer (perm : Fin d ≃ Col I (PairIndex I)) :
    ∀ᶠ m : ℕ in atTop, ∀ level : ℕ, 1 ≤ level → ∀ [NeZero (m^level)],
    let N := m^level
    let LabelsG := Multiplicative (Fin d → ZMod N)
    ∀ {K F L G : Type} [Field K] [NumberField K] [Algebra K ℂ] [NormedField F] [NumberField F]
      [Algebra K F] [NontriviallyNormedField L] [CharZero L]
      [CompleteSpace L] [IsUltrametricDist L] [AddCommGroup G] {A₀ : AbelianVariety K}
      (E : VectorExtension A₀)
    (e₀ : A₀.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e₀]
    (s₀ : ∀ i, standardObject A₀ e₀ i ⟶ E.total)
    (c g₂ g₃ : K) (model : MarkedArchClassical E e₀ s₀ c g₂)
    (φ : (A₀.pointsOver F) ≃+ ((markedShort g₂ g₃).baseChange F).Point)
    (compat : ∀ z x y h, φ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e₀ ⁻¹ᵁ U K 2, pivotRatios e₀ 2 z hy = ![x,y,1])
    (τ : F →ₐ[K] ℂ) (k : Fin E.degree) (deg : E.degree = 1) (hc : c ≠ 0)
    (hs₀ : ∀ i, s₀ i ≫ E.projection = standardMap A₀ e₀ i)
    (lg : ((markedShort g₂ g₃).baseChange F).Point → ℂ)
    (law : ∀ a, model.projC (lg a) = restrictPoints A₀.variety (changeArrow τ) (φ.symm a))
    (D : SigmaExtension ((markedShort g₂ g₃).baseChange F).Point F)
    (b : I → (A₀.pointsOver F)) {T : (PairIndex I) → Type} [∀ j, AddCommGroup (T j)]
    (p : ∀ j, T j →+ (A₀.pointsOver F)) (κ : ∀ j, (p j).ker ≃+ Additive Fˣ)
    (S : ∀ j, (A₀.pointsOver F) → T j) (hs : ∀ j x, p j (S j x) = x)
    (hμ : ∀ j u v, κ j ⟨S j u + S j v - S j (u+v), by
      change p j _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ u) (φ v) (φ (b j.val.2)))
    (Q : G) (π : I → G →+ (A₀.pointsOver F)) (fT : ∀ j, G →+ T j) (pf : ∀ j x, p j (fT j x) = π j.val.1 x)
    (coords : killedBy N (A₀.pointsOver F) ≃+ ZMod N × ZMod N)
    (basis : killedBy N G ≃+ TorsionCoords I N)
    (hbetti : ∀ a i, π i (basis.symm a).val = (coords.symm (a.1 i)).val)
    (R : ↥(AddSubgroup.zmultiples Q ⊔ killedBy N G))
    (h : I → ↥(AddSubgroup.zmultiples Q ⊔ killedBy N G) →+ E.ambientPoints F)
    (proj : ∀ i r, E.project _ (h i r) = π i r.val)
    (hQ : N • Q = R.val) (free : ∀ i (m : ℤ), m • π i R.val = 0 → m = 0)
    (killV : ∀ i x, N • x = 0 → π i x.val = 0 → h i x = 0)
    (he₀ : e₀ ≫ projection (Fin 3) K = A₀.variety.hom) (l₁ l₂ : K)
    (image : Set.range e₀ = ↑(vectorCubicSet l₁ l₂))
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
    (value : ∀ i, σ (rankArchTorusSectionBeta E e₀ s₀ c k (h i R)) = t i - longL (M₀.map σ) W Z (z i))
    (pos : 0 < N) (cop : ¬ prime ∣ N)
    (b₀ : M₀.toAffine.Point → F)
    (law₀ : JetModelSlopeLaw M₀ M₀ (AddEquiv.refl (killedBy N M₀.toAffine.Point)) b₀)
    (C₀ : WeierstrassCurve.Affine ℂ) (u₀ : ℂ →+ C₀.Point)
    (aff : ∀ w, model.S w ≠ 0 → ∃ he, u₀ w = WeierstrassCurve.Affine.Point.some
      (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he)
    (d1 : C₀.a₁ = 0) (d2 : C₀.a₂ = 0) (d3 : C₀.a₃ = 0)
    (size : Nat.card {a : (M₀.map σ).toAffine.Point // N • a = 0} = N^2)
    (root : ZMod N ≃+ killedBy N (Additive Fˣ))
    (axis : ∀ (a : PairIndex I → ZMod N) j, fT j (basis.symm (0,a)).val = ((κ j).symm (root (a j)).val).val)
    (gamma : (PairIndex I) → L)
    (hN : 4 < N * N)
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]

    (n : ℕ) (params : MarkParam I (PairIndex I) → L)
    (series : PowerSeries F) (c₁ t₁ : I → F)
    (ok : (Fin d → ZMod N) → Prop)
    (values : (Fin d → ZMod N) → I → Fin 3 → F)
    (hseries : PowerSeries.map σ series = scalarSeries (longX W⁻¹ Z (M₀.map σ).b₂))
    (hparams : ∀ j, ‖params (.inl j)‖ ≤ ((prime:ℝ)^39)⁻¹)
    (hg : ∀ j, ‖gamma j‖ < (prime:ℝ)^(-(1:ℝ)/((prime:ℝ)-1)))
    (hgamma : ∀ j, params (.inl (.inr j)) = gamma j)
    (bad : Finset LabelsG) (hb : bad.card * (2 * ⌊smoothR m⌋₊^40) ≤ Fintype.card LabelsG)
    (hgood : ∀ y ∉ bad, ok y.toAdd),
    let pair := fun i (k : upperMarks i) => (⟨(i,k.val),k.property⟩ : PairIndex I)
    let tor := manyNodeDoubleRows (n • R.val) (n • Q) (show N • (n • Q) = n • R.val by rw [smul_comm,hQ])
      basis coords coords perm (rawWindowTorus (markedShort g₂ g₃) (fun i (k : upperMarks i) => b k.val) φ
        (fun r z _ y => hpMarkedTor (J := upperMarks (I := I)) (T := fun i k => T (pair i k))
          (fun i k => p (pair i k)) (fun i k => κ (pair i k))
          (fun i k => S (pair i k)) (fun i k => hs (pair i k))
          (fun i k => fT (pair i k)) r z (fun _ => y)))
    let sub := AddSubgroup.zmultiples Q ⊔ killedBy N G
    let hq₀ : Q ∈ sub := (show AddSubgroup.zmultiples Q ≤ sub from le_sup_left) (AddSubgroup.mem_zmultiples Q)
    let R' : sub := R
    let Q' : sub := ⟨Q,hq₀⟩
    let hQ' : N • Q' = R' := Subtype.ext hQ
    let basis' := rankArchTorusBasis sub le_sup_right basis
    let fT' := fun j => (fT j).comp sub.subtype
    let tor' := manyNodeDoubleRows (n • R') (n • Q') (show N • (n • Q') = n • R' by rw [smul_comm,hQ'])
      basis' coords coords perm (rawWindowTorus (markedShort g₂ g₃) (fun i (k : upperMarks i) => b k.val) φ
        (fun r z _ y => hpMarkedTor (J := upperMarks (I := I)) (T := fun i k => T (pair i k))
          (fun i k => p (pair i k)) (fun i k => κ (pair i k))
          (fun i k => S (pair i k)) (fun i k => hs (pair i k))
          (fun i k => fT' (pair i k)) r z (fun _ => y)))
    let coordinates := chosenTowerBaseCoord E e₀ s₀ c k coords
    let P := rankArchDiskLong ((markedShort g₂ g₃).baseChange F) σ (M₀.map σ) (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) s4 s6
    let H₁ := H.comap (P.comp φ.toAddMonoidHom)
    let scale := fun i => -2*markedX (φ (b i))/markedY (φ (b i))
    let ρ := fun j : (PairIndex I) => fun x : G => scale j.val.2 * (markedCoordinate (p j) (κ j) (S j) (hs j) (fT j x) : F)
    let M := longX W⁻¹ Z (M₀.map σ).b₂
    let W₁ := fun j : (PairIndex I) => fun v : E.ambientPoints F =>
      hValue (initialH M (σ (markedX (φ (E.project _ v)))) (σ (markedY (φ (E.project _ v))))
        (σ (rankArchTorusSectionBeta E e₀ s₀ c k v)) (σ (algebraMap K F g₂))) (z j.val.2)
    let U₀ := AddSubgroup.zmultiples Q ⊔ killedBy N G
    let V := fun j : (PairIndex I) => fun x : U₀ => W₁ j (h j.val.1 x)
    ∀ (base : ∀ j : (PairIndex I),
      let x := z j.val.1
      let q := z j.val.2
      σ (ρ j R.val) / (σ (scale j.val.2) * ((x+q)*hValue (sigmaSeries M) (x+q)) /
        (x*hValue (sigmaSeries M) x*(q*hValue (sigmaSeries M) q))*NormedSpace.exp (-t j.val.1*q)) =
        NormedSpace.exp (gamma j)),
    let β := fun _ : PsiAxis I => coords
    let root₁ := fun a => ((root a).val.toMul : F)
    let point := fun x => (⟨orbitMarkedPoint (n • Q) basis x,rankArchOrbitMem n Q basis x⟩ : U₀)
    let projection₁ := fun i => rankArchTorusRow (π i) H₁
    (∀ keep : LabelsG → Prop, (∀ y, keep y → ok y.toAdd) →
    (∀ y₀ : LabelsG, keep y₀ → ∀ j : PairIndex I,
      projection₁ j.val.1 (orbitMarkedPoint (n • Q) basis (y₀.toAdd ∘ perm.symm)) ≠ 0) →
    rankArchGeneratedGeom prime perm coords coordinates root σ n params (algebraMap K F g₂)
      series c₁ t₁ (fun a => keep (Multiplicative.ofAdd a)) values M H₁
      (fun i a => projection₁ i (orbitMarkedPoint (n • Q) basis (a ∘ perm.symm)))
      (fun j a => V j (point (a ∘ perm.symm)))) →
    ∃ (keep : LabelsG → Prop) (except : Q484.CompareFull.BoundedFrequency d m → Finset LabelsG),
      (∀ u, (except u).card * ⌊smoothR m⌋₊^40 ≤ Fintype.card LabelsG) ∧
      (∀ u y, y ∉ except u → ok y.toAdd ∧ keep y) ∧
    chosenTowerLocal prime perm (chosenTowerLabel E e₀ coords) (chosenTowerCoord E e₀ s₀ c k) root σ n params
      (algebraMap K F g₂) series c₁ t₁ (fun a => keep (Multiplicative.ofAdd a)) values tor' := by
  filter_upwards [rankArchGeneratedBad perm] with m short
  intro level hl hn N LabelsG K F L G _ _ _ _ _ _ _ _ _ _ _ A₀ E e₀ _ s₀ c g₂ g₃ model φ compat τ k deg hc hs₀ lg law D b T _
  intro p κ S hs hμ Q π fT pf coords basis hbetti R h proj hQ free killV he₀ l₁ l₂ image realize σ
  intro mark Λ ex ey zero dz hf₂ hf₃ prime _ _ M₀ _ _ _ W Z h1 h2 h3 h4 h6 hw hflow hg₂ hg₃ z t hz ht nz₁ hR hRb
  intro H e he r4 r6 s4 s6 ez eq value pos cop b₀ law₀ C₀ u₀ aff d1 d2 d3 size root axis gamma hN _ _
  intro n params series c₁ t₁ ok values hseries hparams hg hgamma bad hb hgood
  intro pair tor sub hq₀ R' Q' hQ' basis' fT' tor' coordinates P H₁ scale ρ M W₁ U₀ V base β root₁ point projection₁ geom
  obtain ⟨keep,exc,hc₀,good,hkeep,nz⟩ := short level hl g₂ g₃ φ Q π coords basis hbetti R hQ σ prime M₀
    z hz H e s4 s6 ez cop size n ok bad hb hgood
  refine ⟨keep,exc,hc₀,good,?_⟩
  have et : tor = tor' := rankArchGeneratedUTor (markedShort g₂ g₃) b φ p κ S hs fT n R.val Q hQ
    basis coords perm sub le_sup_right R.property hq₀
  rw [← et]
  exact rankArchGeneratedWindow E e₀ s₀ c g₂ g₃ model φ compat τ k deg hc hs₀ lg law D b
    p κ S hs hμ Q π fT pf coords basis hbetti R h proj hQ free killV he₀ l₁ l₂ image realize σ
    mark Λ ex ey zero dz hf₂ hf₃ prime M₀ W Z h1 h2 h3 h4 h6 hw hflow hg₂ hg₃ z t hz ht nz₁ hR hRb
    H e he r4 r6 s4 s6 ez eq value pos cop b₀ law₀ C₀ u₀ aff d1 d2 d3 size root axis gamma hN
    perm n params series c₁ t₁ (fun a => keep (Multiplicative.ofAdd a)) values hseries hparams hg hgamma base nz
    (geom keep hkeep nz)
#print axioms rankArchGeneratedPer
end Q484.HeightFull
