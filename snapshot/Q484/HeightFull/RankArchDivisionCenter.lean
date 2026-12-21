import Q484.HeightFull.RankArchReadyCenter
import Q484.HeightComplex.RankArchTowerActual
import Q484.HeightComplex.RankArchTowerActualFull
import Q484.HeightFull.ActionMilneFamily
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
open Q484.Height.IntegralTorus

open Q484.Height Q484.Height.MarkedUnit Filter Topology
local notation "O" => Over.mk (𝟙 (Spec (CommRingCat.of K)))
local notation "BK" => schemePoints C.variety O
open Q484.AddGraph
attribute [local instance] sectionAlgebra
open Q484.HeightComplex Q484.Main Q484.Curve Q484.HeightGrid WeierstrassCurve.Affine
open Q484.Height.ComplexFactor Q484.Height.MarkedProjection Q484.Crystal
set_option quotPrecheck false
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
variable {I : Type} [LinearOrder I] [Fintype I]
local notation "Ku" => (upperMarks (I:=I))
local notation "pair" => (fun (i : I) (j : upperMarks i) => (⟨(i,j.val),j.property⟩ : PairIndex I))


private theorem rankArchCenterSpan (P : FW.Periods) (z : ℂ) :
    ∃ a b : ℝ, z = a * P.a + b * P.b := by
  let f : (ℝ × ℝ) →ₗ[ℝ] ℂ :=
    { toFun := fun x => x.1 • P.a + x.2 • P.b
      map_add' := by intro x y; simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_smul' := by intro r x; simp [smul_add, mul_smul] }
  have hi : Function.Injective f := by
    intro x y h
    have he := P.independent (x - y).1 (x - y).2 (by
      have hz : f (x - y) = 0 := by rw [map_sub,h,sub_self]
      simpa [f,Complex.real_smul] using hz)
    exact sub_eq_zero.mp (Prod.ext he.1 he.2)
  have hd : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ ℂ := by
    simp [Module.finrank_prod, Complex.finrank_real_complex]
  obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi z
  exact ⟨x.1,x.2,by simpa [f,Complex.real_smul] using hx.symm⟩


theorem rankArchDivisionCenter [NumberField K] (L : Type) [Field L] [Algebra K L] [Algebra L ℂ] [IsScalarTower K L ℂ]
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
    (D : SigmaExtension (markedShort g₂ g₃).Point K) (φK : BK →+ (markedShort g₂ g₃).Point) (P : ∀ i, Ku i → BK)
    (inj : Function.Injective φK)
    (compat : ∀ z x y h, φK z = .some x y h →
      ∃ hy : (markedSelfEquiv C.variety z).toMul.left (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U K 2,
        pivotRatios e 2 (markedSelfEquiv C.variety z) hy = ![x,y,1])
    (sur : Function.Surjective φK) (originPt : (markedShort g₂ g₃).Point) (hA : addOrderOf originPt = 0)
    {T : PairIndex I → Over (Spec (.of K))} [∀ j, GrpObj (T j)] [∀ j, IsCommMonObj (T j)]
    (p : ∀ j, T j ⟶ C.variety) [∀ j, IsMonHom (p j)]
    (log : (markedShort g₂ g₃).Point → ℂ) (realize : ∀ a b c, algebraMap K ℂ ((D.μ a b c).toMul : K) =
      sigmaMultiply data.S (log a) (log b) (log c))
    (lift : ∀ a, markedTransport (markedComplexCurve (F:=K) g₂ g₃) (u (data.projC (log a))) =
      markedMapPoint (algebraMap K ℂ) g₂ g₃ a)
    {points : I → (markedShort g₂ g₃).Point} (ind : LinearIndependent ℤ points)
    (labels : ∀ i j, φK (P i j) = points j.val)
    [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    (torusLaw : Q484.JointCrystal.CurveFieldTorusLaw K)
    (m : ∀ i j, ActionMilneModel (p (pair i j)) e (restrictPoints C.variety (fieldPointArrow K ℂ) (P i j))) :
    let moveL := markedTransport (markedComplexCurve (F:=K) g₂ g₃)
    let proj := moveL.toAddMonoidHom.comp (u.toAddMonoidHom.comp data.projC)
    let move := markedTransport (markedComplexCurve (F:=ℂ) g₂ g₃)
    let uni := move.symm.toAddMonoidHom.comp proj
    let φ := u.trans (moveL.trans (markedTransport (vectorGridShort (L:=ℂ) g₂ g₃)).symm)
    let mark := fun i j => restrictPoints C.variety (fieldPointArrow K ℂ) (P i j)
    let pc := fun i j => mapFieldPoints (L := ℂ) (p (pair i j))
    ∃ (logF : ((markedShort g₂ g₃).baseChange ℂ).Point → ℂ)
      (DF : SigmaExtension ((markedShort g₂ g₃).baseChange ℂ).Point ℂ),
      (∀ a, uni (logF a) = complexPointEmbedding (markedShort g₂ g₃) ℂ a) ∧
      (∀ a b d, algebraMap ℂ ℂ ((DF.μ a b d).toMul : ℂ) =
        sigmaMultiply data.S (logF a) (logF b) (logF d)) ∧
      (∀ a, logF (φ (restrictPoints C.variety (fieldPointArrow K ℂ) a)) = log (φK a)) ∧
      (∀ a, φ (data.projC (logF a)) = a) ∧
    ∃ (κ : ∀ i j, (pc i j).ker ≃+ Additive ℂˣ)
      (sF : ∀ i j, C.pointsOver ℂ → schemePoints (T (pair i j)) (Over.mk (fieldSpecMap K ℂ)))
      (hsF : ∀ i j a, pc i j (sF i j a) = a),
      ∃ (hi : ∀ i j a, ((κ i j).symm a).val.toMul = unitPoint K ℂ Unit (fun _ => a) ≫ (m i j).inc)
      (hμ : ∀ i j a b, κ i j ⟨sF i j a + sF i j b - sF i j (a+b), by
        change pc i j _ = 0
        rw [map_sub,map_add,hsF,hsF,hsF,sub_self]⟩ = DF.μ (φ a) (φ b) (φ (mark i j))),
      (∀ i j b, b ≠ 0 → b ≠ -mark i j →
        ∃ v : Over.mk (fieldSpecMap K ℂ) ⟶ vectorOpen C (m i j).Uₐ,
          v ≫ vectorOpenMap C (m i j).Uₐ = b.toMul ∧
          v ≫ actionMilneSection (m i j) = (sF i j b).toMul) ∧
    let q := fun j : PairIndex I => φ (mark j.val.1 ⟨j.val.2,j.property⟩)
    let z := fun i => log (points i)
    let embed := fun j : PairIndex I => rankArchValueEmbed (L:=L) DF (q j) (p j)
      (κ j.val.1 ⟨j.val.2,j.property⟩) (sF j.val.1 ⟨j.val.2,j.property⟩)
      (hsF j.val.1 ⟨j.val.2,j.property⟩) φ.toAddMonoidHom (hμ j.val.1 ⟨j.val.2,j.property⟩)
    ∀ {G G₀ : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G] [GrpObj G₀] [IsCommMonObj G₀]
    (R : schemePoints G O) (R₀ : schemePoints G₀ O) (r : G ⟶ G₀) [IsMonHom r]
    (hr : markedGroundMap r R = R₀)
    (u₀ : G₀ ⟶ ∏ᶜ fun _ : I => C.variety) (v₀ : G₀ ⟶ ∏ᶜ T)
    (sq : IsPullback u₀ v₀ (fibreBaseArrow I C.variety) (fibreTupleArrow p))
    [∀ i, IsMonHom (u₀ ≫ Pi.π (fun _ : I => C.variety) i)] [∀ j, IsMonHom (v₀ ≫ Pi.π T j)]
    (b : I → (G ⟶ C.variety)) [∀ i, IsMonHom (b i)]
    (base : ∀ i, φK (markedGroundMap (b i) R) = points i)
    (hb : ∀ i, φK (markedGroundMap (u₀ ≫ Pi.π (fun _ : I => C.variety) i) R₀) = points i)
    (n : ℕ) (hn : 2 ≤ n)
    (U : ∀ i, Ku i → C.variety.left.Opens) (sec : ∀ i j, vectorOpen C (U i j) ⟶ T (pair i j))
    (units : ∀ i, Ku i → Kˣ)
    (hπ : ∀ i j, sec i j ≫ p (pair i j) = vectorOpenMap C (U i j))
    (selected : ∀ i j, U i j = (m i j).Uₐ ∧ HEq (sec i j) (actionMilneSection (m i j)))
    (hunit : ∀ i j, ∃ u : O ⟶ vectorOpen C (U i j), u ≫ vectorOpenMap C (U i j) = (n • R).toMul ≫ b i ∧
      ((Additive.ofMul ((n • R).toMul ≫ (r ≫ v₀ ≫ Pi.π T (pair i j))) : schemePoints (T (pair i j)) O) -
        Additive.ofMul (u ≫ sec i j)).toMul = unitSections K Unit (fun _ => Additive.ofMul (units i j)) ≫ (m i j).inc)
    (t : I → ℂ) (gamma : PairIndex I → ℂ),
    (∀ j, Complex.exp (gamma j - t j.val.1 * z j.val.2) = DF.rankArchValue data.S logF (q j)
       (embed j (mapFieldPoints (v₀ ≫ Pi.π T j) (restrictPoints G₀ (fieldPointArrow K L) R₀))) (z j.val.1)) →
    ∀ i : I, ∀ j : Ku i, algebraMap K ℂ (units i j : K) * sigmaInverse data.S (n • z i) (z j.val) =
      Complex.exp (centerExtend (n • gamma) (.inl i) j - (n • t i) * z j.val) := by
  intro moveL proj move uni φ mark pc
  obtain ⟨rigid,hmon,comult,_,heq⟩ := actionMilneFamily e g₂ g₃ u rep φK inj compat data.projC log lift P
    (fun i j => T (pair i j)) (fun i j => p (pair i j)) torusLaw m
  have hq (i : I) (j : Ku i) : φK (P i j) ≠ 0 := by rw [labels]; exact ind.ne_zero _
  obtain ⟨logF,DF,lawF,realizeF,same,ll,κ,sF,hsF,hi,hμ,chart⟩ :=
    rankArchTowerActualFull Vec e he s c g₂ data g₃ u rep D φK P inj compat sur originPt hA
      (fun i j => T (pair i j)) (fun i j => p (pair i j)) log realize lift hq torusLaw m
  refine ⟨logF,DF,lawF,realizeF,same,ll,κ,sF,hsF,hi,hμ,chart,?_⟩
  intro q z embed G G₀ _ _ _ _ R R₀ r _ hr u₀ v₀ sq _ _ b _ base hb n hn U sec units hπ selected hunit t gamma
  have ex (w) : φ (data.projC w) = 0 ↔ ∃ a, data.Λ a = w := by
    rw [map_eq_zero_iff _ φ.injective,data.exactness]
  have span (w : ℂ) : ∃ a b : ℝ, w = a * data.Λ (1,0) + b * data.Λ (0,1) := by
    simpa [data.eq,FW.period] using rankArchCenterSpan data.periods w
  exact rankArchReadyCenter L R R₀ r hr p u₀ v₀ sq b φK ind labels base hb n hn m U sec units hπ selected hunit
    DF φ.toAddMonoidHom φ.injective κ sF hsF hi hμ (fun i j b nz _ neg => chart i j b nz neg) data.S logF (φ.toAddMonoidHom.comp data.projC)
    data.h ex span ll realizeF log same t gamma

#print axioms rankArchDivisionCenter
end Q484.HeightFull
