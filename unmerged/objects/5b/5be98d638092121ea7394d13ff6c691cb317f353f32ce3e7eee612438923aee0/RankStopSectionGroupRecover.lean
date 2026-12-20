import Q484.HeightFull.RankStopSectionGroupChain
import Q484.HeightFull.RankStopSectionTorsionRecover
import Q484.HeightFull.RankStopSectionChainUniform
import Q484.HeightFull.RankStopSectionGroupData
import Q484.HeightFull.RankStopSectionChainActual
import Q484.HeightFull.RankStopSectionCoordinateCast
import Q484.HeightFull.RankStopSectionChain
import Q484.HeightFull.RankStopMassAxisRead
import Q484.SingleCrystal.ChainRootAxisLaw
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
variable {I E F K : Type} [LinearOrder I] [AddCommGroup E]
    [Field K] [Field F] [Algebra K F]  [Algebra F ℂ] {N : ℕ} [NeZero N]
    [NumberField K] [NumberField F]
    (M₁ : ManyNodeVectorModel K)
set_option quotPrecheck false
local notation "A₀" => (M₁.A.pointsOver F)
local notation "A₁" => (M₁.A.pointsOver F)
variable
    (P₀ Q : E) (hQ : N • Q = P₀)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    {d : ℕ} [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (idx : Fin d ≃ Col I (PairIndex I))
local notation "G" => (Fin d → ZMod N)
local notation "Lab" => Labels (upperMarks (I := I))

local notation "Idx" => I ⊕ (Bool × Fin 2)
open CategoryTheory AlgebraicGeometry Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Division
include hQ in
theorem rankStopSectionGroupRecover 
    (β : killedBy N (M₁.A.pointsOver F) ≃+ ZMod N × ZMod N) [Fintype I] [DistribMulAction (F ≃ₐ[K] F) E]
    [Algebra K ℂ] [IsScalarTower K F ℂ] [IsScalarTower ℚ F ℂ]

    {a : K} (B : MarkedArchClassical M₁.E M₁.e M₁.s M₁.c a) (b : K)
    (z t : I → ℂ) (centerValue : PairIndex I → ℂ)
    (π : I → E →+ A₁)
    (mult : ℕ) (cop : mult.Coprime N)
    (fixed : ∀ g : F ≃ₐ[K] F, g • P₀ = P₀)
    (eq : ∀ (g : F ≃ₐ[K] F) i z, π i (g • z) = g • π i z)
    (row : ∀ z, (basis z).1 = coordinateKilledBy N I β (torsionProjection N (AddMonoidHom.pi π) z))
    (free : ∀ i (m : ℤ), m • π i P₀ = 0 → m = 0) (coeff : I → K)
    (φ₁ : A₁ →+ Point ((markedShort a b).baseChange F))
    (inj : Function.Injective φ₁)
    (compat : ∀ z x y h, φ₁ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M₁.e ⁻¹ᵁ U K 2, pivotRatios M₁.e 2 z hy = ![x,y,1])
    (deg : M₁.E.degree = 1)
    (ρ : M₁.A.pointsOver ℂ ≃+ Point (((markedShort a b).baseChange F).baseChange ℂ))
    (hcast : ∀ y, ρ (restrictPoints M₁.A.variety (changeArrow (IsScalarTower.toAlgHom K F ℂ)) y) =
      complexPointEmbedding (markedShort a b) F (φ₁ y))
    (C : EllipticChart Lab) (hz : C.ζ = B.ζ)
    (chart : ∀ i, WindowChart C B.periods B.Λ B.quasi i (markedShort a b) F)
    (hu : ∀ i x, (chart i).u x = ρ (B.projC x))
    (imag : K) (Y : ∀ i, Lab i → K)
    (hi : algebraMap K ℂ imag = Complex.I)
    (hg : algebraMap K ℂ a = C.g₂)
    (hY : ∀ i j, algebraMap K ℂ (Y i j) = C.Y (C.q i j))
    (hz₀ : ∀ i, complexPointEmbedding (markedShort a b) F (φ₁ (π i P₀)) = ρ (B.projC (z i)))
    (hm : ∀ v : ℤ × ℤ, complexPointEmbedding (markedShort a b) F (φ₁ (β.symm (v.1,v.2)).val) =
      ρ (B.projC (B.Λ v / N)))
    (marks : I → schemePoints M₁.A.variety (CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id (AlgebraicGeometry.Spec (.of K)))))
    (mark : ∀ i : I, upperMarks i → A₁)
    (markEq : ∀ i j, mark i j = restrictPoints M₁.A.variety (fieldPointArrow K F) (marks j.val))
    {Tor : ∀ i : I, upperMarks i → Type} [∀ i j, AddCommGroup (Tor i j)]
    [∀ i j, DistribMulAction (F ≃ₐ[K] F) (Tor i j)]
    (πT : ∀ i j, Tor i j →+ M₁.A.pointsOver F) (κ : ∀ i j, (πT i j).ker ≃+ Additive Fˣ)
    (S : ∀ i j, M₁.A.pointsOver F → Tor i j) (hs : ∀ i j b, πT i j (S i j b) = b)
    (liftT : ∀ i j, E →+ Tor i j)
    (projT : ∀ i j z, πT i j (liftT i j z) = π i z)
    (hl : ∀ (g : F ≃ₐ[K] F) i j z, liftT i j (g • z) = g • liftT i j z)
    (section_map : ∀ (g : F ≃ₐ[K] F) i j b, b ≠ 0 → b ≠ mark i j → b ≠ -mark i j →
      g • S i j b = S i j (g • b))
    (kernel_map : ∀ (g : F ≃ₐ[K] F) i j (x y : (πT i j).ker), g • x.val = y.val →
      g ((κ i j x).toMul : F) = ((κ i j y).toMul : F)) 

    (hn : ∀ i j, mark i j ≠ 0)
    (hp : ∀ i j, ρ (B.projC (C.q (.inl i) j)) = complexPointEmbedding (markedShort a b) F (φ₁ (mark i j)))
    (he : ∀ (g : F ≃ₐ[K] F) (y : A₁), φ₁ (g • y) = Point.map (W' := markedShort a b) g.toAlgHom (φ₁ y))
    (D : SigmaExtension (Point ((markedShort a b).baseChange F)) F)
    (hS : C.S = B.S)
    (root : ZMod N ≃+ killedBy N (Additive Fˣ))
    (hroot : algebraMap F ℂ ((root 1).val.toMul : F) = Complex.exp (2 * Real.pi * Complex.I / N))
    (col : ∀ x, (basis x).1 = 0 → ∀ i j, liftT i j x.val =
      ((κ i j).symm (root ((basis x).2 ⟨(i,j.val),j.property⟩)).val).val)
    (hmark : ∀ i j, π j.val P₀ = mark i j) :
    let u := ρ.toAddMonoidHom.comp B.projC
    let embedF := complexPointEmbedding (markedShort a b) F
    let log := fun x => Function.invFun u (embedF x)
    let law : ∀ x, u (log x) = embedF x := fun x =>
      Function.invFun_eq ((show Function.Surjective u from ρ.surjective.comp B.onto) (embedF x))
    let ev : ∀ x, u x = 0 ↔ ∃ v, B.Λ v = x := by
      intro x
      change ρ (B.projC x) = 0 ↔ _
      rw [map_eq_zero_iff ρ ρ.injective,B.exactness]
    let sigma : SigmaPeriods C.S B.Λ B.quasi := by rw [hS]; exact B.h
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
    letI := rankStopSectionAction N Q₀ (fun g : F ≃ₐ[K] F => by rw [hQ₀,fixed])
    let cQ : U₁ := ⟨Q₀,le_sup_left (a:=AddSubgroup.zmultiples Q₀) (b:=killedBy N E)
      (AddSubgroup.mem_zmultiples_iff.mpr ⟨1,one_smul ℤ Q₀⟩)⟩
    let cR := N • cQ
    let π' := fun i => (π i).comp U₁.subtype
    let tors := (rankStopSectionTorsion N Q₀).trans c
    let lift' := fun i j => (liftT i j).comp U₁.subtype
    ∀ (h : I → U₁ →+ M₁.E.ambientPoints F)
    (proj : ∀ i x, M₁.E.project _ (h i x) = π i x.val)
    (beta : ∀ i, rankArchTorusSectionBeta M₁.E M₁.e M₁.s M₁.c M₁.k (h i cR) = algebraMap K F (coeff i))
    (hR : ∀ i, restrictPoints M₁.E.total (changeArrow (IsScalarTower.toAlgHom K F ℂ)) (h i (mult • cR)) =
      B.expV (mult • z i,t i)),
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
  intro u embedF log law ev sigma realize hμ lift q w V initial
  have oldRow (x : TorsionCoords I N) (i : I) :
      π i (basis.symm x).val = (β.symm (x.1 i)).val := by
    have e := row (basis.symm x)
    rw [basis.apply_symm_apply] at e
    have e' := congrArg (coordinateKilledBy N I β).symm e
    rw [AddEquiv.symm_apply_apply] at e'
    exact congrArg (fun y : killedBy N (I → A₁) => y.val i) e'.symm
  obtain ⟨c,hr,hc,ht,hd,Q₀,Q',hQ₀,hmul,hQ',hq,center⟩ :=
    rankStopSectionTorsionRecover D V φ₁ π mark πT κ S hs liftT projT hμ β root basis oldRow
      col hm hroot (complexPointEmbedding_injective (markedShort a b) F) q (fun i j => (hp i j).symm)
      ev log law mult cop P₀ Q hQ hmark z t centerValue hz₀ initial
  subst Q'
  have newRow : ∀ x, (c x).1 = coordinateKilledBy N I β (torsionProjection N (AddMonoidHom.pi π) x) := by
    intro x
    apply (coordinateKilledBy N I β).symm.injective
    rw [AddEquiv.symm_apply_apply]
    apply Subtype.ext
    funext i
    have e := hr (c x) i
    rw [c.symm_apply_apply] at e
    exact e.symm
  have colT (x : killedBy N E) (hx : (c x).1 = 0) (i : I) (j : upperMarks i) :
      liftT i j x.val = ((κ i j).symm (root ((c x).2 ⟨(i,j.val),j.property⟩)).val).val := by
    have hz' := hr (c x) i
    rw [c.symm_apply_apply,hx,Pi.zero_apply,map_zero] at hz'
    let y : (πT i j).ker := ⟨liftT i j x.val,(projT i j x.val).trans hz'⟩
    have hy := hc x hx i j
    change D.sectionLift (φ₁ (mark i j)) (πT i j) (κ i j) (S i j) (hs i j) φ₁ (hμ i j) y.val = _ at hy
    rw [D.sectionLift_kernel] at hy
    have hy' : κ i j y = (root ((c x).2 ⟨(i,j.val),j.property⟩)).val :=
      congrArg (fun a : D.Point (φ₁ (mark i j)) => a.value) hy
    rw [← hy',AddEquiv.symm_apply_apply]
  refine ⟨c,Q₀,hQ₀,newRow,hc,colT,hq,center,?_⟩
  exact rankStopSectionGroupChain M₁ P₀ Q₀ hQ₀ c idx β B b (fun i => mult • z i) t centerValue π
    mult fixed eq newRow free coeff φ₁ inj compat deg ρ hcast C hz chart hu imag Y hi hg hY hq hm
    marks mark markEq πT κ S hs liftT projT hl section_map kernel_map hn hp he D hS realize hμ ht center
#print axioms rankStopSectionGroupRecover
end
end Q484.JointCrystal


