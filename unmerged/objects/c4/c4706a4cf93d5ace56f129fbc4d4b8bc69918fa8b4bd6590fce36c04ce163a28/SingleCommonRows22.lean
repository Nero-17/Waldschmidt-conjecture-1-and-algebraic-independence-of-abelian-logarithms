import Q484.SignedFull.SingleGeneratedKept22
import Q484.SignedFull.SingleChartBudget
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
theorem singleCommonRows22 (perm : Fin d ≃ Col I (PairIndex I)) {d₁ : ℕ} (single : Fin d₁ ≃ SingleCol I (PairIndex I)) :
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
    [(markedShort g₂ g₃).IsElliptic]
    (φ₀ : V.A.points →+ (markedShort g₂ g₃).Point) (sur : Function.Surjective φ₀)
    (orig : I → (markedShort g₂ g₃).Point) (ind₀ : LinearIndependent ℤ orig),
    let b := fun i => V.A.extend F (Function.surjInv sur (orig i))
    ∀ {T : (PairIndex I) → Type} [∀ j, AddCommGroup (T j)]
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
    (hQ : N • Q = R.val) 
    (killV : ∀ i x, N • x = 0 → π i x.val = 0 → h i x = 0)
    (he₀ : V.e ≫ projection (Fin 3) K = V.A.variety.hom) (l₁ l₂ : K)
    (image : Set.range V.e = ↑(vectorCubicSet l₁ l₂))
    (realize : ∀ a b c, τ ((D.μ a b c).toMul : F) = sigmaMultiply model.S (lg a) (lg b) (lg c))
    (σ : F →+* L) 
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
    (series : PowerSeries F)
    (hz₀ : ∀ i, params (.inl (.inl (i,0))) = z i)
    (ht₀ : ∀ i, params (.inl (.inl (i,1))) = t i)
    (hβ : ∀ i, params (.inr i) = longL (M₀.map σ) W Z (z i))
    (hseries : PowerSeries.map σ series = scalarSeries (longX W⁻¹ Z (M₀.map σ).b₂))
    (hparams : ∀ j, ‖params (.inl j)‖ ≤ ((prime:ℝ)^39)⁻¹)
    (hg : ∀ j, ‖gamma j‖ < (prime:ℝ)^(-(1:ℝ)/((prime:ℝ)-1)))
    (hgamma : ∀ j, params (.inl (.inr j)) = gamma j),
    let c₁ := fun i => (markedX (φ (b i)))⁻¹
    let t₁ := fun i => markedY (φ (b i))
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
    let Y := Multiplicative (Fin d₁ → ZMod N)
    let pull := single.symm ∘ collapseCol ∘ perm
    let ok := manyNodeDoubleRows (n • R.val) (n • Q) (show N • (n • Q) = n • R.val by rw [smul_comm,hQ])
      basis coords coords perm (manyNodeDoubleGood (fun x i => π i x) (fun i (k : upperMarks i) => b k.val))
    let removed := Finset.univ.filter (fun y : Y => ¬ ok (y.toAdd ∘ pull))
    (removed.card * (2 * ⌊smoothR m⌋₊^40) ≤ Fintype.card Y) ∧
    (∀ shift : Equiv.Perm Y, ∃ arch : Finset Y, removed ⊆ arch ∧
      (arch \ removed).card * N^2 ≤ (Fintype.card I+2) * Fintype.card Y ∧
      arch.card * ⌊smoothR m⌋₊^40 ≤ Fintype.card Y ∧
      ∀ β' : killedBy N (killedBy N (V.E.ambientPoints F)) ≃+ ZMod N × ZMod N,
      ∀ δ : ZMod N ≃+ ZMod N, ∀ y ∉ arch, ok (y.toAdd ∘ pull) ∧
        ∀ j, chosenGeneratorBase β' (chosenBasisChange (chosenTowerLabel V.E V.e coords) β' δ
          (((shift y).toAdd ∘ single.symm) ∘ collapseCol)) j ≠ 0) ∧
    ∃ (keep : LabelsG → Prop) (exc : Finset Y),
      (exc \ removed).card * N^2 ≤ (Fintype.card I+2) * Fintype.card Y ∧
      exc.card * ⌊smoothR m⌋₊^40 ≤ Fintype.card Y ∧
      (∀ y ∉ exc, keep (Multiplicative.ofAdd (y.toAdd ∘ pull)) ∧ ok (y.toAdd ∘ pull)) ∧
    chosenTowerLocal prime perm (chosenTowerLabel V.E V.e coords) (chosenTowerCoord V.E V.e V.s V.c V.k) root σ n params
      (algebraMap K F g₂) series c₁ t₁ (fun a => keep (Multiplicative.ofAdd a)) values tor := by
  letI : Fintype (Col I (PairIndex I)) := Fintype.ofEquiv (Fin d) perm
  filter_upwards [singleGeneratedKept22 perm single, chosenTowerSingleHalf (K:=upperMarks (I:=I)) single, singleChartBudget single] with m run half budget
  intro level hl hn N LabelsG K F L G _ _ _ _ _ _ _ _ _ _ _ V g₂ g₃ model _ φ compat τ deg hc hs₀ lg law D _ φ₀ sur orig ind₀ b T _
  intro p κ S hs hμ Q π fT pf coords basis hbetti R h pv agree proj hQ killV he₀ l₁ l₂ image realize σ
  intro Λ ex ey zero dz hf₂ hf₃ prime _ _ M₀ _ _ _ W Z h1 h2 h3 h4 h6 hw hflow hg₂ hg₃ z t hz ht nz₁
  intro H e he r4 r6 s4 s6 ez eq value pos cop b₀ law₀ _ u rep size root axis gamma hN _ _
  intro n params series hz₀ ht₀ hβ hseries hparams hg hgamma c₁ t₁
  intro pair base₀ vec values tor scale ρ M base Y pull
  intro ok removed
  have row := markedBasisProjection basis coords (AddMonoidHom.pi π) hbetti
  obtain ⟨chart,hchart,valid,_⟩ := half level hl (n • R.val) (n • Q) (by rw [smul_comm,hQ]) basis coords
    (AddMonoidHom.pi π) (fun i (k : upperMarks i) => b k.val) row
  have hr : removed ⊆ chart := by
    intro y hy
    by_contra h
    apply (Finset.mem_filter.mp hy).2
    have he : (y.toAdd ∘ pull) ∘ perm.symm = (y.toAdd ∘ single.symm) ∘ collapseCol := by
      funext a
      simp [pull]
    unfold ok manyNodeDoubleRows
    dsimp only
    rw [he]
    exact valid y h
  have small := (Nat.mul_le_mul_right _ (Finset.card_le_card hr)).trans hchart
  refine ⟨small,?_,?_⟩
  · intro shift
    obtain ⟨bad,count,cost,good⟩ := budget level hl coords shift
    refine ⟨removed ∪ bad,Finset.subset_union_left,?_,?_,?_⟩
    · have sub : (removed ∪ bad) \ removed ⊆ bad := by
        intro y hy
        obtain ⟨hu,hout⟩ := Finset.mem_sdiff.mp hy
        exact (Finset.mem_union.mp hu).resolve_left hout
      exact (Nat.mul_le_mul_right _ (Finset.card_le_card sub)).trans count
    · refine (Nat.mul_le_mul_right _ (Finset.card_union_le removed bad)).trans ?_
      linarith only [small,cost]
    intro β' δ y hy
    constructor
    · by_contra hn
      exact hy (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
    intro j
    rw [chosenBasisChange_base]
    exact good (chosenTowerLabel V.E V.e coords) y (fun h => hy (Finset.mem_union_right _ h)) j
  exact run level hl V g₂ g₃ model φ compat τ deg hc hs₀ lg law D φ₀ sur orig ind₀ p κ S hs hμ Q π fT pf coords basis hbetti
    R h pv agree proj hQ killV he₀ l₁ l₂ image realize σ Λ ex ey zero dz hf₂ hf₃ prime M₀ W Z
    h1 h2 h3 h4 h6 hw hflow hg₂ hg₃ z t hz ht nz₁ H e he r4 r6 s4 s6 ez eq value pos cop b₀ law₀
    u rep size root axis gamma hN n params series hz₀ ht₀ hβ hseries hparams hg hgamma base
#print axioms singleCommonRows22
end Q484.HeightFull
