import Q484.JointCrystal.Entry75LongBetti
import Q484.JointCrystal.Entry75OpenChart
import Q484.JointCrystal.Entry75SchemeCast
import Q484.JointCrystal.Entry75ReferencePresentation
import Q484.JointCrystal.Entry75LegendreGlobal
import Q484.JointCrystal.Entry75RationalMultiplier
import Q484.JointCrystal.Entry75FromShort
import Q484.JointCrystal.Entry75SchemeRational
import Q484.JointCrystal.Entry75ComplexInputs
open CategoryTheory.Limits
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.JointCrystal Q484.CrystalFull
open Q484.Height Q484.Division
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry

attribute [local instance] weierstrassKernelAction weierstrassKernelUnits
open Filter Q484.Mixed Q484.Projection.ProjectiveChart

open Q484.SingleCrystal Q484.Smooth Q484.Tensor Q484.Compression Q484.MovingCompare Q484.General Q484.Scales
set_option maxHeartbeats 4800000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
local instance entry75LongModelPrimeFact (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩
open Q484.Criterion NumberField
open scoped TensorProduct PeriodPair Topology
attribute [local instance] WindowTorus.group WindowTorus.comm
theorem entry75LongModel
    {L : Type} [Field L] [CharZero L] [DecidableEq L] [IsAlgClosed L] [Algebra.IsAlgebraic ℚ L]
    (liftCurve : WeierstrassCurve L) [liftCurve.IsElliptic] (α : AddMonoid.End liftCurve.toAffine.Point)
    (cohom : Module.End L (transportH1 liftCurve)) (A : Matrix (Fin 2) (Fin 2) L)
    (short : A = traceGauge (-(liftCurve.b₂/12)) * transportCohomMatrix liftCurve liftCurve cohom * traceGauge (liftCurve.b₂/12))
    (hns : ∀ n : ℤ, ∃ x, α x ≠ n • x)
    {K : Type} [Field K] [NumberField K] [Algebra K L] [IsGalois K L] [Algebra L ℂ]
    [DecidableEq K] (W₀ : WeierstrassCurve.Affine K) (href : W₀.map (algebraMap K L) = liftCurve)
    [Algebra K ℂ] [IsScalarTower K L ℂ]
  (lattice : entry75LatticeExistence) (uniform : entry75ShortUniformization)
  (A₀ : AbelianVariety K) (b₀ : A₀.pointsOver L ≃+ (W₀.baseChange L).Point)
  (c₀ : A₀.pointsOver ℂ ≃+ ((W₀.baseChange L).baseChange ℂ).Point)
    (Tgraph : Bool × Bool → MvPolynomial Bool L) (haGraph : represents liftCurve Tgraph α)
    (X : Over (Spec (.of L))) [GrpObj X] [IsCommMonObj X]
    (bL : fieldRows X L ≃+ (W₀.baseChange L).Point)
    (bC : fieldRows X ℂ ≃+ ((W₀.baseChange L).baseChange ℂ).Point)
    (g : X ⟶ X) [IsMonHom g]
    (action : ∀ (eq : liftCurve = W₀.baseChange L) y,
      (eq ▸ α : AddMonoid.End (W₀.baseChange L).Point) (bL y) = bL (mapFieldPoints g y))
    (j : Spec (.of (W₀.baseChange L).CoordinateRing) ⟶ X.left) [IsOpenImmersion j]
    (o : Spec (.of L) ⟶ X.left)
    (outside : Disjoint (Set.range o) (Set.range j))
    (hj : j ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap L (W₀.baseChange L).CoordinateRing)))
    (ho : o = (0 : fieldRows X L).toMul.left)
    (coordL : ∀ (y : fieldRows X L) (v : (W₀.baseChange L).CoordinateRing →+* L),
      y.toMul.left = Spec.map (CommRingCat.ofHom v) ≫ j →
      affineCoords (W₀.baseChange L) (bL y) = v ∘ traceRingCoords (W₀.baseChange L))
    (coordC : ∀ (y : fieldRows X ℂ) (v : (W₀.baseChange L).CoordinateRing →+* ℂ),
      y.toMul.left = Spec.map (CommRingCat.ofHom v) ≫ j →
      affineCoords ((W₀.baseChange L).baseChange ℂ) (bC y) = v ∘ traceRingCoords (W₀.baseChange L))
    [dec : DecidableEq liftCurve.toAffine.FunctionField] 
    (pull : liftCurve.toAffine.FunctionField →ₐ[L] liftCurve.toAffine.FunctionField)
    (hp : ∃ chart : TraceAtlas liftCurve.toAffine, tracePullEval chart α pull)
    (act : transportCohomRealizes liftCurve liftCurve pull cohom)

    : entry75LongBettiData liftCurve α := by
  letI : (W₀.baseChange L).IsElliptic := by
    change (W₀.map (algebraMap K L)).IsElliptic
    rw [href]
    infer_instance
  letI : ((W₀.baseChange L).baseChange ℂ).IsElliptic := by
    change ((W₀.baseChange L).map (algebraMap L ℂ)).IsElliptic
    exact ⟨by rw [WeierstrassCurve.map_Δ]; exact (W₀.baseChange L).isUnit_Δ.map _⟩
  letI : ((W₀.baseChange L).baseChange L).IsElliptic := inferInstanceAs (W₀.baseChange L).IsElliptic
  have hr := entry75ReferencePresentation (L := L) lattice uniform W₀ A₀ b₀ c₀
  let reference := hr.choose
  have hpp := hr.choose_spec.2.2.2
  let pp := hpp.choose
  have periods := hpp.choose_spec.1
  have orient := hpp.choose_spec.2.1
  have std := hpp.choose_spec.2.2
  have chartL := entry75OpenChartAt (F:=L) (W₀.baseChange L) X bL j o outside hj ho coordL
  have chart := entry75OpenChartAt (F:=ℂ) (W₀.baseChange L) X bC j o outside hj ho coordC
  have cast := entry75SchemeCast (W₀.baseChange L) X bL bC j o outside chartL chart
  have nz : bC.toAddMonoidHom.comp ((mapFieldPoints (L:=ℂ) g).comp bC.symm.toAddMonoidHom) ≠ 0 := by
    intro he
    subst liftCurve
    obtain ⟨x,hx⟩ := hns 0
    rw [zero_smul] at hx
    obtain ⟨y,rfl⟩ := bL.surjective x
    have e := DFunLike.congr_fun he (bC (towerPoints L L ℂ X y))
    change bC (mapFieldPoints g (bC.symm (bC (towerPoints L L ℂ X y)))) = 0 at e
    rw [bC.symm_apply_apply] at e
    have nat : towerPoints L L ℂ X (mapFieldPoints g y) =
        mapFieldPoints g (towerPoints L L ℂ X y) :=
      congrArg Additive.ofMul (Category.assoc (towerArrow L L ℂ) y.toMul g).symm
    rw [← nat,← cast,← action rfl] at e
    change Point.baseChange (W' := W₀.baseChange L) L ℂ (α (bL y)) = 0 at e
    have ne : ∀ P : (W₀.baseChange L).Point, P ≠ 0 → Point.baseChange (W' := W₀.baseChange L) L ℂ P ≠ 0 := by
      intro P hp
      cases P with
      | zero => exact (hp rfl).elim
      | some => intro hn; contradiction
    exact ne _ hx e
  have rat := entry75SchemeRational (W₀.baseChange L) X bC g j o outside hj chart nz
  have ker : ∀ z, reference.exp z = 0 ↔ z ∈ pp.lattice := by
    intro z
    change _ ↔ z ∈ (pp.lattice : Set ℂ)
    rw [← periods]
    exact reference.exactness z
  have mul := entry75RationalMultiplier ((W₀.baseChange L).baseChange ℂ) reference.exp pp
    reference.hexp ker (entry75FromShort _ reference.exp pp std) _ rat
  obtain ⟨fc,⟨eval,comm⟩,_⟩ := entry75SchemeCommL W₀ X bL bC liftCurve α g cast action
  have hfc : fc = bC.toAddMonoidHom.comp ((mapFieldPoints (L:=ℂ) g).comp bC.symm.toAddMonoidHom) := by
    ext x
    obtain ⟨y,rfl⟩ := bC.surjective x
    change fc (bC y) = bC (mapFieldPoints g (bC.symm (bC y)))
    rw [eval, bC.symm_apply_apply]
  rw [← hfc] at rat mul
  have param := entry75FromShort ((W₀.baseChange L).baseChange ℂ) reference.exp pp std
  have hrefEll : (W₀.map (algebraMap K L)).IsElliptic := by rw [show (W₀.map (algebraMap K L)) = liftCurve from href]; infer_instance
  subst liftCurve
  letI : WeierstrassCurve.IsElliptic (W₀.baseChange L) := hrefEll
  letI : DecidableEq (W₀.baseChange L).FunctionField := dec
  obtain ⟨hfGraph,hu,unifX,unifY,hleg⟩ := entry75ComplexInputs (W₀.baseChange L) α Tgraph haGraph
    fc rat (comm rfl) pull hp entry75LegendreGlobal reference.Λ reference.hinj orient reference.exp pp periods param
  exact entry75LongBetti (W₀.baseChange L) α cohom A short hns W₀ rfl reference
    pp periods fc Tgraph haGraph hfGraph mul _ pull hu act unifX unifY hleg
#print axioms entry75LongModel
end Q484.JointCrystal

