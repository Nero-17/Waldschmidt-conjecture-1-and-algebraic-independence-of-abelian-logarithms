import Q484.HeightFull.TorusGalois
import Q484.HeightFull.RankStopSectionCenterGround
import Q484.HeightFull.RankArchReadyCenter
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
open Q484.Projection.ProjectiveChart AlgebraicGeometry.AffineSpace
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K]
    {C : AbelianVariety K} {T : Over (Spec (CommRingCat.of K))} [GrpObj T]
    [IsCommMonObj T]
    [Algebra K ℂ]
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))
local notation "G" => schemePoints T (Over.mk (fieldSpecMap K ℂ))
open Q484.Height.IntegralTorus
local notation "H" => schemePoints C.variety (Over.mk (fieldSpecMap K K))
local notation "V" => schemePoints T (Over.mk (fieldSpecMap K K))

open Q484.Height Q484.Height.MarkedUnit Filter Topology
local notation "O" => Over.mk (𝟙 (Spec (CommRingCat.of K)))
local notation "BK" => schemePoints C.variety O
open Q484.AddGraph
attribute [local instance] sectionAlgebra
open Q484.HeightComplex Q484.Main Q484.Curve Q484.HeightGrid WeierstrassCurve.Affine
open Q484.Height.ComplexFactor Q484.Height.MarkedProjection
set_option maxRecDepth 16000
set_option synthInstance.maxSize 8192
open Q484.Crystal
set_option maxHeartbeats 9500000
set_option quotPrecheck false
variable {I : Type} [LinearOrder I] [Fintype I]
local notation "pair" => (fun (i : I) (j : upperMarks i) => (⟨(i,j.val),j.property⟩ : PairIndex I))
theorem generatedKernelMap {F : Type} [Field F] [Algebra K F]
    (p : schemePoints T (Over.mk (fieldSpecMap K F)) →+ C.pointsOver F)
    (κ : p.ker ≃+ Additive Fˣ) (inc : schemeTorus K Unit ⟶ T)
    (hi : ∀ a, (κ.symm a).val.toMul = unitPoint K F Unit (fun _ => a) ≫ inc)
    (g : F ≃ₐ[K] F) (x y : p.ker) (h : g • x.val = y.val) :
    g ((κ x).toMul : F) = ((κ y).toMul : F) := by
  let a := Additive.ofMul (Units.map g.toRingEquiv.toRingHom.toMonoidHom (κ x).toMul)
  have he : κ.symm a = y := by
    apply Subtype.ext
    apply Additive.toMul.injective
    rw [hi,← h]
    change _ = galoisArrow g ≫ x.val.toMul
    have hx := hi (κ x)
    rw [AddEquiv.symm_apply_apply] at hx
    rw [hx,← Category.assoc,unitPoint_galois]
  exact congrArg (fun t : Additive Fˣ => (t.toMul : F)) (κ.symm_apply_eq.mp he)

theorem generatedSectionMap {F : Type} [Field F] [Algebra K F]
    (P : C.points) (U' : C.variety.left.Opens) (s : vectorOpen C U' ⟶ T)
    (S : C.pointsOver F → schemePoints T (Over.mk (fieldSpecMap K F)))
    (good : ∀ a, a ≠ 0 → a ≠ -C.extend F P →
      ∃ w : Over.mk (fieldSpecMap K F) ⟶ vectorOpen C U',
        w ≫ vectorOpenMap C U' = a.toMul ∧ w ≫ s = (S a).toMul)
    (g : F ≃ₐ[K] F) (a : C.pointsOver F) (nz : a ≠ 0) (neg : a ≠ -C.extend F P) :
    g • S a = S (g • a) := by
  obtain ⟨w,hw,ew⟩ := good a nz neg
  have gn : g • a ≠ 0 := fun h => nz (MulAction.injective g (h.trans (smul_zero g).symm))
  have gm : g • C.extend F P = C.extend F P := smul_extendPoints g P
  have ge : g • a ≠ -C.extend F P := by
    intro h
    apply neg
    apply MulAction.injective g
    change g • a = g • (-C.extend F P)
    rw [smul_neg,gm,h]
  obtain ⟨v,hv,ev⟩ := good _ gn ge
  letI := actionVectorOpenMono C U'
  have same : galoisArrow g ≫ w = v := by
    apply (cancel_mono (vectorOpenMap C U')).mp
    rw [Category.assoc,hw,hv]
    rfl
  apply Additive.toMul.injective
  change galoisArrow g ≫ (S a).toMul = _
  rw [← ew,← Category.assoc,same,ev]

theorem rankStopSectionGeneratedCenterFull [NumberField K]
    (Vec : VectorExtension C)
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = C.variety.hom)
    (s : ∀ i, standardObject C e i ⟶ Vec.total) (c g₂ : K)
    (data : MarkedArchClassical Vec e s c g₂)
    (g₃ : K) [(((markedShort g₂ g₃).baseChange K).baseChange ℂ).toAffine.IsElliptic]
    (u : C.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange K).baseChange ℂ).Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange K).baseChange ℂ),
      tripleToAffine (((markedShort g₂ g₃).baseChange K).baseChange ℂ) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (D : SigmaExtension (markedShort g₂ g₃).Point K) (φK : BK →+ (markedShort g₂ g₃).Point) (P : ∀ i, upperMarks i → BK)
    (inj : Function.Injective φK)
    (compat : ∀ z x y h, φK z = .some x y h →
      ∃ hy : (markedSelfEquiv C.variety z).toMul.left (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U K 2,
        pivotRatios e 2 (markedSelfEquiv C.variety z) hy = ![x,y,1])
    (sur : Function.Surjective φK) (originPt : (markedShort g₂ g₃).Point) (hA : addOrderOf originPt = 0)
    (T₀ : PairIndex I → Over (Spec (.of K))) [∀ j, GrpObj (T₀ j)] [∀ j, IsCommMonObj (T₀ j)]
    (p₀ : ∀ j, T₀ j ⟶ C.variety) [∀ j, IsMonHom (p₀ j)]
    (log : (markedShort g₂ g₃).Point → ℂ) (realize : ∀ a b c, algebraMap K ℂ ((D.μ a b c).toMul : K) =
      sigmaMultiply data.S (log a) (log b) (log c))
    (lift : ∀ a, markedTransport (markedComplexCurve (F:=K) g₂ g₃) (u (data.projC (log a))) =
      markedMapPoint (algebraMap K ℂ) g₂ g₃ a)
    [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    (torusLaw : Q484.JointCrystal.CurveFieldTorusLaw K)
    (models : ∀ i j, ActionMilneModel (p₀ (pair i j)) e
      (restrictPoints C.variety (fieldPointArrow K ℂ) (P i j)))
    {G₀ : Over (Spec (.of K))} [GrpObj G₀] [IsCommMonObj G₀]
    (u₀ : G₀ ⟶ ∏ᶜ fun _ : I => C.variety) (v₀ : G₀ ⟶ ∏ᶜ T₀)
    (sq : IsPullback u₀ v₀ (fibreBaseArrow I C.variety) (fibreTupleArrow p₀))
    [∀ i, IsMonHom (u₀ ≫ Pi.π (fun _ : I => C.variety) i)] [∀ j, IsMonHom (v₀ ≫ Pi.π T₀ j)]
    (R : schemePoints G₀ O)
    {points : I → (markedShort g₂ g₃).Point} (ind : LinearIndependent ℤ points)
    (labels : ∀ i j, φK (P i j) = points j.val)
    (base : ∀ i, φK (markedGroundMap (u₀ ≫ Pi.π (fun _ : I => C.variety) i) R) = points i)
    (n : ℕ) (hn : 2 ≤ n)
    (L : Type) [Field L] [Algebra K L] [Algebra L ℂ] [IsScalarTower K L ℂ]
    {A : Type} [AddCommGroup A] (DC : SigmaExtension A ℂ) (φC : C.pointsOver ℂ ≃+ A)
    (κC : ∀ i j, (mapFieldPoints (L:=ℂ) (p₀ (pair i j))).ker ≃+ Additive ℂˣ)
    (sc : ∀ i j, C.pointsOver ℂ → schemePoints (T₀ (pair i j)) (Over.mk (fieldSpecMap K ℂ)))
    (hsc : ∀ i j (a : C.pointsOver ℂ), mapFieldPoints (p₀ (pair i j)) (sc i j a) = a)
    (hiC : ∀ i j a, ((κC i j).symm a).val.toMul = unitPoint K ℂ Unit (fun _ => a) ≫ (models i j).inc)
    (hμC : ∀ i j (a b : C.pointsOver ℂ), κC i j ⟨sc i j a + sc i j b - sc i j (a+b), by
      change mapFieldPoints (p₀ (pair i j)) _ = 0
      rw [map_sub,map_add,hsc,hsc,hsc,sub_self]⟩ = DC.μ (φC a) (φC b) (φC (restrictPoints C.variety (fieldPointArrow K ℂ) (P i j))))
    (chartC : ∀ i j (a : C.pointsOver ℂ), a ≠ 0 → a ≠ -restrictPoints C.variety (fieldPointArrow K ℂ) (P i j) →
      ∃ v : Over.mk (fieldSpecMap K ℂ) ⟶ vectorOpen C (models i j).Uₐ,
        v ≫ vectorOpenMap C (models i j).Uₐ = a.toMul ∧ v ≫ actionMilneSection (models i j) = (sc i j a).toMul)
    (logC : A → ℂ) (span : ∀ w : ℂ, ∃ a b : ℝ, w = a * data.Λ (1,0) + b * data.Λ (0,1))
    (ll : ∀ a, φC (data.projC (logC a)) = a)
    (realizeC : ∀ a b c, algebraMap ℂ ℂ ((DC.μ a b c).toMul : ℂ) = sigmaMultiply data.S (logC a) (logC b) (logC c))
    (same : ∀ x, logC (φC (restrictPoints C.variety (fieldPointArrow K ℂ) x)) = log (φK x))
    (z t : I → ℂ) (gamma : PairIndex I → ℂ) (hz : ∀ i, z i = log (points i)) :
    let T' := fun i j => T₀ (pair i j)
    let π := fun i j => p₀ (pair i j)
    let f := fun i j => v₀ ≫ Pi.π T₀ (pair i j)
    let qC := fun j : PairIndex I => φC (restrictPoints C.variety (fieldPointArrow K ℂ) (P j.val.1 ⟨j.val.2,j.property⟩))
    let embed := fun j : PairIndex I => rankArchValueEmbed (L:=L) DC (qC j) (p₀ j)
      (κC j.val.1 ⟨j.val.2,j.property⟩) (sc j.val.1 ⟨j.val.2,j.property⟩)
      (hsc j.val.1 ⟨j.val.2,j.property⟩) φC.toAddMonoidHom (hμC j.val.1 ⟨j.val.2,j.property⟩)
    (∀ j, Complex.exp (gamma j - t j.val.1 * z j.val.2) = DC.rankArchValue data.S logC (qC j)
       (embed j (mapFieldPoints (v₀ ≫ Pi.π T₀ j) (restrictPoints G₀ (fieldPointArrow K L) R))) (z j.val.1)) →
    let pr₀ := fun i j => markedGroundMap (π i j)
    let x₀ := fun i j => markedGroundMap (f i j) (n • R)
    ∃ (κ₀ : ∀ i j, (pr₀ i j).ker ≃+ Additive Kˣ)
      (s₀ : ∀ i j, C.points → schemePoints (T' i j) O)
      (hs₀ : ∀ i j a, pr₀ i j (s₀ i j a) = a)
      , 
    ∀ {F : Type} [Field F] [CharZero F] [Algebra K F] [Algebra F ℂ] [IsScalarTower K F ℂ],
    let moveL := markedTransport (markedComplexCurve (F:=K) g₂ g₃)
    let proj := moveL.toAddMonoidHom.comp (u.toAddMonoidHom.comp data.projC)
    let move := markedTransport (markedComplexCurve (F:=F) g₂ g₃)
    let uni := move.symm.toAddMonoidHom.comp proj
    let mark := fun i j => restrictPoints C.variety (fieldPointArrow K F) (P i j)
    ∀ (DF : SigmaExtension ((markedShort g₂ g₃).baseChange F).Point F)
      (φ : C.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F)) (_ : Function.Injective φ)
      (_ : ∀ z x y h, φ z = .some x y h →
        ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2, pivotRatios e 2 z hy = ![x,y,1])
      (logF : Point ((markedShort g₂ g₃).baseChange F) → ℂ)
      (lawF : ∀ a, uni (logF a) = complexPointEmbedding (markedShort g₂ g₃) F a)
      (realizeF : ∀ a b c, algebraMap F ℂ ((DF.μ a b c).toMul : F) =
        sigmaMultiply data.S (logF a) (logF b) (logF c)),
    let p := fun i j => mapFieldPoints (L := F) (π i j)
    ∃ (κ : ∀ i j, (p i j).ker ≃+ Additive Fˣ)
      (sF : ∀ i j, C.pointsOver F → schemePoints (T' i j) (Over.mk (fieldSpecMap K F)))
      (hsF : ∀ i j a, p i j (sF i j a) = a),
      (∀ i j a, ((κ i j).symm a).val.toMul = unitPoint K F Unit (fun _ => a) ≫ (models i j).inc) ∧
      ∃ hμ : ∀ i j a b, κ i j ⟨sF i j a + sF i j b - sF i j (a+b), by
        change p i j _ = 0
        rw [map_sub,map_add,hsF,hsF,hsF,sub_self]⟩ = DF.μ (φ a) (φ b) (φ (mark i j)),
      let tr := fun i j => restrictPoints (T' i j) (fieldPointArrow K F)
      let ext := restrictPoints C.variety (fieldPointArrow K F)
      (∀ i j, tr i j (x₀ i j) = mapFieldPoints (f i j) (n • restrictPoints G₀ (fieldPointArrow K F) R)) ∧
      (∀ i j a, ext (pr₀ i j a) = p i j (tr i j a)) ∧
      (∀ i j a, tr i j ((κ₀ i j).symm (Additive.ofMul a)).val =
        ((κ i j).symm (Additive.ofMul (Units.map (algebraMap K F).toMonoidHom a))).val) ∧
      (∀ i j, tr i j (s₀ i j (pr₀ i j (x₀ i j))) = sF i j (ext (pr₀ i j (x₀ i j)))) ∧
      (∀ (i : I) (j : upperMarks i) (y : C.pointsOver F), y ≠ 0 → y ≠ -mark i j →
        ∀ v : Over.mk (fieldSpecMap K F) ⟶ vectorOpen C (models i j).Uₐ,
          v ≫ vectorOpenMap C (models i j).Uₐ = y.toMul →
          sF i j y = Additive.ofMul (v ≫ actionMilneSection (models i j))) ∧
      (∀ (g : F ≃ₐ[K] F) (i : I) (j : upperMarks i) (b : C.pointsOver F), b ≠ 0 → b ≠ mark i j → b ≠ -mark i j →
        g • sF i j b = sF i j (g • b)) ∧
      (∀ (g : F ≃ₐ[K] F) (i : I) (j : upperMarks i) (x y : (p i j).ker), g • x.val = y.val →
        g ((κ i j x).toMul : F) = ((κ i j y).toMul : F)) ∧
      ∀ (i : I) (j : upperMarks i) (h : SigmaPeriods data.S data.Λ data.quasi)
        (ex : ∀ z, uni z = 0 ↔ ∃ a, data.Λ a = z),
        (DF.coordinates (complexPointEmbedding (markedShort g₂ g₃) F) uni data.S logF lawF realizeF h ex).value
          (φ (mark i j)) (((DF.sectionLift (φ (mark i j)) (p i j) (κ i j) (sF i j) (hsF i j) φ
            (hμ i j)).comp (mapFieldPoints (f i j))) (n • restrictPoints G₀ (fieldPointArrow K F) R)) (n • z i) (z j.val) =
            Complex.exp (centerExtend (n • gamma) (.inl i) j - (n • t i) * z j.val) := by
  intro T' π f qC embed hg pr₀ x₀
  let b := fun i => u₀ ≫ Pi.π (fun _ : I => C.variety) i
  have hf : ∀ i j, f i j ≫ π i j = b i := by
    intro i j
    simpa only [fibreBaseArrow,fibreTupleArrow,Category.assoc,Pi.lift_comp_π,f,π,b] using
      (congrArg (fun a => a ≫ Pi.π (fun _ : PairIndex I => C.variety) (pair i j)) sq.w.symm)
  obtain ⟨κ₀,s₀,hs₀,Op,sec,units,hπ,selected,hunit,tower⟩ :=
    rankStopSectionCenterGround Vec e he s c g₂ data g₃ u rep D φK P inj compat sur originPt hA
      T' π log realize lift (fun i j => (labels i j).trans_ne (ind.ne_zero _)) torusLaw models
      R b f hf ind labels base n hn
  have exC (w) : φC (data.projC w) = 0 ↔ ∃ a, data.Λ a = w := by
    rw [map_eq_zero_iff _ φC.injective,data.exactness]
  have hu : ∀ i j, ∃ v : O ⟶ vectorOpen C (Op i j), v ≫ vectorOpenMap C (Op i j) = (n • R).toMul ≫ b i ∧
      ((Additive.ofMul ((n • R).toMul ≫ (𝟙 G₀ ≫ v₀ ≫ Pi.π T₀ (pair i j))) : schemePoints (T₀ (pair i j)) O) -
        Additive.ofMul (v ≫ sec i j)).toMul = unitSections K Unit (fun _ => Additive.ofMul (units i j)) ≫ (models i j).inc := by
    simpa only [Category.id_comp] using hunit
  have hcent := rankArchReadyCenter L R R (𝟙 G₀) (by
      apply Additive.toMul.injective
      exact Category.comp_id R.toMul) p₀ u₀ v₀ sq b φK ind labels base base n hn models Op sec units
    hπ selected hu DC φC.toAddMonoidHom φC.injective κC sc hsc hiC hμC (fun i j a nz _ neg => chartC i j a nz neg)
    data.S logC (φC.toAddMonoidHom.comp data.projC) data.h exC span ll realizeC log same t gamma
  have hz' : z = fun i => log (points i) := funext hz
  rw [hz'] at hg ⊢
  have hc := hcent hg
  refine ⟨κ₀,s₀,hs₀,?_⟩
  intro F _ _ _ _ _ moveL proj move uni mark DF φ injF compatF logF lawF realizeF p
  obtain ⟨κ,sF,hsF,hi,hμ,chart,tx,tp,tk,ts,init⟩ := tower DF φ injF compatF logF lawF realizeF
  have good : ∀ (i : I) (j : upperMarks i) (y : C.pointsOver F), y ≠ 0 → y ≠ -mark i j →
        ∃ v : Over.mk (fieldSpecMap K F) ⟶ vectorOpen C (models i j).Uₐ,
          v ≫ vectorOpenMap C (models i j).Uₐ = y.toMul ∧
          v ≫ actionMilneSection (models i j) = (sF i j y).toMul := by
    intro i j y nz neg
    obtain ⟨v,hv,ev⟩ := chart i j y nz neg
    have align (O' : C.variety.left.Opens) (s' : vectorOpen C O' ⟶ T' i j)
        (ee : O' = (models i j).Uₐ) (es : HEq s' (actionMilneSection (models i j)))
        (w : Over.mk (fieldSpecMap K F) ⟶ vectorOpen C O')
        (hw : w ≫ vectorOpenMap C O' = y.toMul) (ew : w ≫ s' = (sF i j y).toMul) :
        ∃ w : Over.mk (fieldSpecMap K F) ⟶ vectorOpen C (models i j).Uₐ,
          w ≫ vectorOpenMap C (models i j).Uₐ = y.toMul ∧
            w ≫ actionMilneSection (models i j) = (sF i j y).toMul := by
      subst O'
      exact ⟨w,hw,(congrArg (fun f => w ≫ f) (eq_of_heq es)).symm.trans ew⟩
    exact align _ _ (selected i j).1 (selected i j).2 v hv ev
  have charts : ∀ (i : I) (j : upperMarks i) (y : C.pointsOver F), y ≠ 0 → y ≠ -mark i j →
        ∀ v : Over.mk (fieldSpecMap K F) ⟶ vectorOpen C (models i j).Uₐ,
          v ≫ vectorOpenMap C (models i j).Uₐ = y.toMul →
          sF i j y = Additive.ofMul (v ≫ actionMilneSection (models i j)) := by
    intro i j y nz neg v hv
    letI := actionVectorOpenMono C (models i j).Uₐ
    obtain ⟨w,hw,ew⟩ := good i j y nz neg
    rw [(cancel_mono (vectorOpenMap C (models i j).Uₐ)).mp (hv.trans hw.symm)]
    exact congrArg Additive.ofMul ew.symm
  refine ⟨κ,sF,hsF,hi,hμ,tx,tp,tk,ts,charts,?_,?_,?_⟩
  · intro g i j a nz _ neg
    exact generatedSectionMap (C:=C) (P i j) _ (sec i j) (sF i j) (chart i j) g a nz neg
  · intro g i j
    exact generatedKernelMap (C:=C) (p i j) (κ i j) (models i j).inc (hi i j) g

  intro i j h ex
  exact init i j h ex _ _ _ (hc i j)
#print axioms rankStopSectionGeneratedCenterFull
end Q484.HeightFull


