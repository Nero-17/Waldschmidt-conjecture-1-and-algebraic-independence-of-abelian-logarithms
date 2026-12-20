import Q484.HeightFull.RankStopSectionGeneratedGroup
import Q484.HeightFull.RankStopSectionGeneratedChart
import Q484.HeightFull.RankStopSectionGeneratedBeta
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection WeierstrassCurve.Affine Q484.HeightGrid Q484.Height.SigmaPeriods
open Q484.Mixed Q484.Height.ComplexFactor Q484.FourierCut Q484.Crystal Q484.Upper
open scoped Classical
noncomputable section
set_option maxHeartbeats 4600000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] modeLabelsFintype
open Q484.HeightFull Q484.Geometry Q484.AddSection Q484.AddGraph ManyNodeVectorModel

open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
variable {I F K : Type} [LinearOrder I]
    [Field K] [Field F] [Algebra K F]  [Algebra F ℂ] {N : ℕ} [NeZero N]
    [NumberField K] [NumberField F]
    (M₁ : ManyNodeVectorModel K)
set_option quotPrecheck false
local notation "A₀" => (M₁.A.pointsOver F)
local notation "A₁" => (M₁.A.pointsOver F)
variable
    {d : ℕ} [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (idx : Fin d ≃ Col I (PairIndex I))
local notation "Lab" => Labels (upperMarks (I := I))

local notation "Idx" => I ⊕ (Bool × Fin 2)
open CategoryTheory AlgebraicGeometry Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Division
open CategoryTheory.Limits Q484.Readout
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6800000
theorem rankStopSectionGeneratedChain [Fintype I]
    [Algebra K ℂ] [IsScalarTower K F ℂ] [IsScalarTower ℚ F ℂ]
    {a : K} (B : MarkedArchClassical M₁.E M₁.e M₁.s M₁.c a) (b : K)
    {X : Over (Spec (.of K))} [GrpObj X] [IsCommMonObj X]
    {T : PairIndex I → Over (Spec (.of K))} [∀ j, GrpObj (T j)] [∀ j, IsCommMonObj (T j)]
    (f : ∀ j, T j ⟶ M₁.A.variety)
    (arrow : X ⟶ (∏ᶜ fun _ : I => M₁.A.variety)) (v : X ⟶ (∏ᶜ T))
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (arrow ≫ Pi.π (fun _ : I => M₁.A.variety) k)]
    [∀ j, IsMonHom (v ≫ Pi.π T j)]
    (Rstar : schemePoints X (Over.mk (𝟙 (Spec (.of K)))))
    (z tC : I → ℂ) (gamma : PairIndex I → ℂ) (mult : ℕ) (cop : mult.Coprime N)
    (marks : I → M₁.A.points) :
    let E := schemePoints X (Over.mk (fieldSpecMap K F))
    let P₀ := restrictPoints X (fieldPointArrow K F) Rstar
    let π := fun i => mapFieldPoints (L:=F) (arrow ≫ Pi.π (fun _ : I => M₁.A.variety) i)
    let liftT := fun (i : I) (j : upperMarks i) => mapFieldPoints (L:=F) (v ≫ Pi.π T ⟨(i,j.val),j.property⟩)
    let πT := fun (i : I) (j : upperMarks i) => mapFieldPoints (L:=F) (f ⟨(i,j.val),j.property⟩)
    let mark := fun (i : I) (j : upperMarks i) => restrictPoints M₁.A.variety (fieldPointArrow K F) (marks j.val)
    let t := fun i => mult • tC i
    let centerValue := mult • gamma
    ∀ (Q : E) (hQ : N • Q = P₀)
      (β : killedBy N A₁ ≃+ ZMod N × ZMod N)
      (basis : killedBy N E ≃+ TorsionCoords I N)
      (root : ZMod N ≃+ killedBy N (Additive Fˣ))
      (hroot : algebraMap F ℂ ((root 1).val.toMul : F) = Complex.exp (2 * Real.pi * Complex.I / N))
      (κ : ∀ i j, (πT i j).ker ≃+ Additive Fˣ)
      (coords : (∀ i j x, πT i j (liftT i j x) = π i x) ∧
        (∀ x i, π i (basis.symm x).val = (β.symm (x.1 i)).val) ∧
        (∀ x, (basis x).1 = 0 → ∀ i j, liftT i j x.val =
          ((κ i j).symm (root ((basis x).2 ⟨(i,j.val),j.property⟩)).val).val))
    (free : ∀ i (m : ℤ), m • π i P₀ = 0 → m = 0) (coeff : I → K)
    (φ₁ : A₁ →+ Point ((markedShort a b).baseChange F))
    (inj : Function.Injective φ₁)
    (compat : ∀ z x y h, φ₁ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M₁.e ⁻¹ᵁ U K 2, pivotRatios M₁.e 2 z hy = ![x,y,1])
    (deg : M₁.E.degree = 1)
    (hζ : ∀ z, B.S z ≠ 0 → HasDerivAt B.ζ (-B.X z) z)
    (uni : M₁.A.pointsOver ℂ ≃+ (((markedShort a b).baseChange K).baseChange ℂ).Point)
    (proj : ℂ →+ (markedShort (algebraMap K ℂ a) (algebraMap K ℂ b)).Point)
    (hproj : proj = (markedTransport (markedComplexCurve (F:=K) a b)).toAddMonoidHom.comp
      (uni.toAddMonoidHom.comp B.projC))
    (affine : ∀ z, B.S z ≠ 0 → ∃ h, proj z = .some (B.X z) (B.Y z/2) h)
    (zeros : ∀ z, B.S z = 0 ↔ proj z = 0)
    (lg : (markedShort a b).Point → ℂ)
    (law : ∀ pt, proj (lg pt) = markedMapPoint (algebraMap K ℂ) a b pt)
    (wp : B.X = FW.wp B.periods) (dlmf : MarkedArchClassical.DlmfZetaPrime) (compact : FW.RainerCompact B.periods)
    (P : I → (markedShort a b).Point) (ind : LinearIndependent ℤ P)
    (nx : ∀ i, markedX (P i) ≠ 0) (ny : ∀ i, markedY (P i) ≠ 0)
    (imag : K) (hi : algebraMap K ℂ imag = Complex.I)
    {L : Type} [Field L] [CharZero L] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
    [Algebra L ℂ] [IsScalarTower K L ℂ] [IsScalarTower F L ℂ] [DecidableEq L]
    (betti : CurveBetti (markedShort a b) L)
    (hexp : betti.exp = (markedTransport (markedComplexCurve (F:=L) a b)).symm.toAddMonoidHom.comp proj)
    (hΛ : betti.Λ = B.Λ)
    (identify : M₁.A.pointsOver L ≃+ Point ((markedShort a b).baseChange L))
    (matchB : ∀ y, β y = betti.basis N (NeZero.ne _) (torsionProjection N
      (identify.toAddMonoidHom.comp (towerPoints K F L M₁.A.variety)) y))
    (hlog : ∀ i, lg (P i) = z i)
    (hmarks : ∀ i, restrictPoints M₁.A.variety (fieldPointArrow K F) (marks i) = π i P₀)
    (hπ : ∀ i, restrictPoints M₁.A.variety (changeArrow (IsScalarTower.toAlgHom K F ℂ)) (π i P₀) = B.projC (z i))
    (hb : ∀ i, algebraMap K ℂ (coeff i) = tC i - B.ζ (z i))
    (Rvec : I → M₁.E.points)
    (matchY : ∀ {M : Type} [Field M] [Algebra K M] (τ : M →ₐ[K] ℂ)
        (Y : I → M₁.E.ambientPoints M),
        (∀ i, M₁.E.project _ (Y i) = restrictPoints M₁.A.variety (fieldPointArrow K M) (marks i)) →
        (∀ i, rankArchTorusSectionBeta M₁.E M₁.e M₁.s M₁.c M₁.k (Y i) = algebraMap K M (coeff i)) →
        ∀ i, mult • Y i = restrictPoints M₁.E.total (fieldPointArrow K M) (Rvec i))
    (hφ : ∀ y, Point.map (W' := markedShort a b) (IsScalarTower.toAlgHom K F L) (φ₁ y) =
        identify (towerPoints K F L M₁.A.variety y)),
    let C := B.markedLogChart hζ proj lg law (fun i (j : upperMarks i) => P j.val)
      affine zeros (fun _ j => nx j.val) (fun _ j => ny j.val)
    let ρ := uni.trans ((markedTransport (markedComplexCurve (F:=K) a b)).trans
      (markedTransport (markedComplexCurve (F:=F) a b)).symm)
    let Y := Q484.Height.MarkedProjection.marks (fun i (j : upperMarks i) => markedY (P j.val))

    ∀
    (S : ∀ i j, M₁.A.pointsOver F → schemePoints (T ⟨(i,j.val),j.property⟩) (Over.mk (fieldSpecMap K F))) (hs : ∀ i j b, πT i j (S i j b) = b)
    (section_map : ∀ (g : F ≃ₐ[K] F) i j b, b ≠ 0 → b ≠ mark i j → b ≠ -mark i j →
      g • S i j b = S i j (g • b))
    (kernel_map : ∀ (g : F ≃ₐ[K] F) i j (x y : (πT i j).ker), g • x.val = y.val →
      g ((κ i j x).toMul : F) = ((κ i j y).toMul : F)) 
    (he : ∀ (g : F ≃ₐ[K] F) (y : A₁), φ₁ (g • y) = Point.map (W' := markedShort a b) g.toAlgHom (φ₁ y))
    (D : SigmaExtension (Point ((markedShort a b).baseChange F)) F)
    ,
    let u := ρ.toAddMonoidHom.comp B.projC
    let embedF := complexPointEmbedding (markedShort a b) F
    let log := fun x => Function.invFun u (embedF x)
    let law : ∀ x, u (log x) = embedF x := fun x =>
      Function.invFun_eq ((show Function.Surjective u from ρ.surjective.comp B.onto) (embedF x))
    let ev : ∀ x, u x = 0 ↔ ∃ v, B.Λ v = x := by
      intro x
      change ρ (B.projC x) = 0 ↔ _
      rw [map_eq_zero_iff ρ ρ.injective,B.exactness]
    let sigma : SigmaPeriods C.S B.Λ B.quasi := B.h
    ∀ (realize : ∀ x y v, algebraMap F ℂ ((D.μ x y v).toMul : F) =
      sigmaMultiply C.S (log x) (log y) (log v))
    (hμ : ∀ i j a b, κ i j ⟨S i j a + S i j b - S i j (a+b), by
      change πT i j _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ₁ a) (φ₁ b) (φ₁ (mark i j)))
,
    let lift := fun i j => (D.sectionLift (φ₁ (mark i j)) (πT i j) (κ i j) (S i j) (hs i j) φ₁ (hμ i j)).comp (liftT i j)
    let q := fun (i : I) (j : upperMarks i) => C.q (.inl i) j
    let w := fun i j => q i j / N
    let V := D.coordinates embedF u C.S log law realize sigma ev
    (∀ i j, V.value (φ₁ (mark i j)) (lift i j (mult • P₀)) (mult • z i) (q i j) =
      Complex.exp (centerExtend centerValue (.inl i) j - t i * q i j)) →
    ∃ (c : killedBy N E ≃+ TorsionCoords I N) (Q₀ : E) (hQ₀ : N • Q₀ = P₀),
    (∀ x, (c x).1 = coordinateKilledBy N I β (torsionProjection N (AddMonoidHom.pi π) x)) ∧
    (∀ x, (c x).1 = 0 → ∀ i j, lift i j x.val =
      D.model.j (φ₁ (mark i j)) (root ((c x).2 ⟨(i,j.val),j.property⟩)).val) ∧
    (∀ x, (c x).1 = 0 → ∀ i j, liftT i j x.val =
      ((κ i j).symm (root ((c x).2 ⟨(i,j.val),j.property⟩)).val).val) ∧
    (∀ i, embedF (φ₁ (π i (mult • Q₀))) = u ((mult • z i) / N)) ∧
    (∀ i j, V.value (φ₁ (mark i j)) (lift i j (mult • Q₀)) ((mult • z i) / N) (q i j) =
      Complex.exp (centerExtend centerValue (.inl i) j / N - t i / N * q i j)) ∧
    let U₁ := AddSubgroup.zmultiples Q₀ ⊔ killedBy N E
    letI := rankStopSectionAction N Q₀ (fun g : F ≃ₐ[K] F => by rw [hQ₀]; exact smul_extendPoints g Rstar)
    let cQ : U₁ := ⟨Q₀,le_sup_left (a:=AddSubgroup.zmultiples Q₀) (b:=killedBy N E)
      (AddSubgroup.mem_zmultiples_iff.mpr ⟨1,one_smul ℤ Q₀⟩)⟩
    let cR := N • cQ
    let π' := fun i => (π i).comp U₁.subtype
    let tors := (rankStopSectionTorsion N Q₀).trans c
    let lift' := fun i j => (liftT i j).comp U₁.subtype
    ∃ h : I → U₁ →+ M₁.E.ambientPoints F,
    (∀ i x, M₁.E.project _ (h i x) = π i x.val) ∧
    (∀ i, rankArchTorusSectionBeta M₁.E M₁.e M₁.s M₁.c M₁.k (h i cR) = algebraMap K F (coeff i)) ∧
    (∀ i, restrictPoints M₁.E.total (changeArrow (IsScalarTower.toAlgHom K F ℂ)) (h i (mult • cR)) = B.expV (mult • z i,t i)) ∧
    (∀ i, h i (mult • cR) = restrictPoints M₁.E.total (fieldPointArrow K F) (Rvec i)) ∧
    let pv := AddMonoidHom.pi h
    let vec := vector M₁ M₁ β β pv
    let tor := fun (r : ZMod N) z (_ : Fin 2 → A₀) (y : Fin 2 → A₁) =>
      hpMarkedTor πT κ S hs (fun i j => lift' i j) r z (fun _ => y)
    let base := AddMonoidHom.pi π'
    let div : N • (mult • cQ) = mult • cR := smul_comm _ _ _
    (∀ i j x y, algebraMap F ℂ ((κ i j ⟨S i j x + S i j y - S i j (x+y), by
      change πT i j _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩).toMul : F) =
      sigmaMultiply C.S (log (φ₁ x)) (log (φ₁ y)) (log (φ₁ (mark i j)))) ∧
    (∀ a', (tors a').1 = coordinateKilledBy N I β (torsionProjection N base a')) ∧
    ChainDoubleInput (mult • cR) (mult • cQ) div tors β β idx (twistPeriods B.Λ B.quasi) (twistPeriods B.Λ B.quasi)
      (twistLiftColumns (fun i => mult • z i) t) centerValue (fun _ => C) (fun _ => B.periods) imag (fun _ => a) Y
      (markedShort a b) (markedShort a b) base mark φ₁ φ₁ vec tor (IsScalarTower.toAlgHom ℚ F ℂ) := by

  intro E P₀ π liftT πT mark t centerValue Q hQ β basis root hroot κ coords free coeff φ₁ inj compat deg
    hζ uni proj hproj affine zeros lg lgLaw wp dlmf compact P ind nx ny imag hi L _ _ _ _ _ _ _ _ _
    betti hexp hΛ identify matchB hlog hmarks hπ hb Rvec matchY hφ C ρ Y S hs section_map kernel_map he D
    u embedF log law ev sigma realize hμ lift q w V initial
  obtain ⟨chart,hcast,hz,hu,_,hg,hY,hm,eq⟩ :=
    M₁.rankStopSectionGeneratedChart B b φ₁ inj compat hζ uni proj hproj affine zeros lg lgLaw wp dlmf compact
      P ind nx ny imag hi betti hexp hΛ identify β matchB hφ
  have hz₀ (i : I) : embedF (φ₁ (π i P₀)) = ρ (B.projC (z i)) :=
    (hcast _).symm.trans (congrArg ρ (hπ i))
  have hn (i : I) (j : upperMarks i) : mark i j ≠ 0 := by
    change restrictPoints _ _ (marks j.val) ≠ 0
    rw [hmarks]
    exact fun e => one_ne_zero (free j.val 1 (by rw [e,smul_zero]))
  have hp (i : I) (j : upperMarks i) : ρ (B.projC (C.q (.inl i) j)) = embedF (φ₁ (mark i j)) := by
    change ρ (B.projC (lg (P j.val))) = embedF (φ₁ (restrictPoints _ _ (marks j.val)))
    rw [hlog,hmarks,hz₀]
  obtain ⟨c,Q₀,hQ₀,row,hc,colT,hq,center,run⟩ := rankStopSectionGeneratedGroup M₁ idx B b f arrow v
    Rstar z tC gamma mult cop marks Q hQ β basis root hroot κ coords free coeff φ₁ inj compat deg ρ hcast
    C hz chart hu imag Y hi hg hY hz₀ hm S hs section_map kernel_map hn hp he D rfl
    (fun i j => (hmarks j.val).symm) realize hμ initial
  obtain ⟨h,pr,bt,hR,hrv⟩ := rankStopSectionGeneratedBeta M₁.E M₁.e M₁.s M₁.c a B M₁.k
    (IsScalarTower.toAlgHom K F ℂ) deg M₁.hc M₁.hs N (NeZero.pos N) π Q₀ P₀ hQ₀ free marks coeff z tC
    mult Rvec hmarks hπ hb matchY
  exact ⟨c,Q₀,hQ₀,row,hc,colT,hq,center,h,pr,bt,hR,hrv,run h pr bt hR⟩
#print axioms rankStopSectionGeneratedChain
end
end Q484.JointCrystal



