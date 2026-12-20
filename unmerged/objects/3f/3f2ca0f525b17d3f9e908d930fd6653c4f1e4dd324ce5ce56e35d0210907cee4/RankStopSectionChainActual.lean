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
    [Field K] [Field F] [Algebra K F] [DecidableEq F] [Algebra F ℂ] {N : ℕ} [NeZero N]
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
theorem rankStopSectionChainActual 
    (β : killedBy N (M₁.A.pointsOver F) ≃+ ZMod N × ZMod N) [Fintype I] [DistribMulAction (F ≃ₐ[K] F) E]
    [Algebra K ℂ] [IsScalarTower K F ℂ] [IsScalarTower ℚ F ℂ]

    {a : K} (B : MarkedArchClassical M₁.E M₁.e M₁.s M₁.c a) (b : K)
    (z t : I → ℂ) (centerValue : PairIndex I → ℂ)
    (π : I → E →+ A₁)
    (proj : ∀ (v : killedBy N E) (i : I), π i v.val = (β.symm ((basis v).1 i)).val)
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
    (hq : ∀ i, complexPointEmbedding (markedShort a b) F (φ₁ (π i Q)) = ρ (B.projC (z i / N)))
    (hm : ∀ v : ℤ × ℤ, complexPointEmbedding (markedShort a b) F (φ₁ (β.symm (v.1,v.2)).val) =
      ρ (B.projC (B.Λ v / N)))
    (marks : I → schemePoints M₁.A.variety (CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id (AlgebraicGeometry.Spec (.of K)))))
    (mark : ∀ i : I, upperMarks i → A₁)
    (markEq : ∀ i j, mark i j = restrictPoints M₁.A.variety (fieldPointArrow K F) (marks j.val))
    (p : E →+ (I → M₁.E.ambientPoints F))
    (hpV : ∀ (g : F ≃ₐ[K] F) z i, p (g • z) i = g • p z i)
    (πeq : ∀ i a, π i a = M₁.E.project _ (p a i))
    {Tor : ∀ i : I, upperMarks i → Type} [∀ i j, AddCommGroup (Tor i j)]
    [∀ i j, DistribMulAction (F ≃ₐ[K] F) (Tor i j)]
    (πT : ∀ i j, Tor i j →+ M₁.A.pointsOver F) (κ : ∀ i j, (πT i j).ker ≃+ Additive Fˣ)
    (S : ∀ i j, M₁.A.pointsOver F → Tor i j) (hs : ∀ i j b, πT i j (S i j b) = b)
    (liftT : ∀ i j, E →+ Tor i j)
    (projT : ∀ i j z, πT i j (liftT i j z) = M₁.E.project _ (p z i))
    (hl : ∀ (g : F ≃ₐ[K] F) i j z, liftT i j (g • z) = g • liftT i j z)
    (section_map : ∀ (g : F ≃ₐ[K] F) i j b, b ≠ 0 → b ≠ mark i j → b ≠ -mark i j →
      g • S i j b = S i j (g • b))
    (kernel_map : ∀ (g : F ≃ₐ[K] F) i j (x y : (πT i j).ker), g • x.val = y.val →
      g ((κ i j x).toMul : F) = ((κ i j y).toMul : F)) 

    (hn : ∀ i j, mark i j ≠ 0)
    (hp : ∀ i j, ρ (B.projC (C.q (.inl i) j)) = complexPointEmbedding (markedShort a b) F (φ₁ (mark i j)))
    (he : ∀ (g : F ≃ₐ[K] F) (y : A₁), φ₁ (g • y) = Point.map (W' := markedShort a b) g.toAlgHom (φ₁ y))
    (hR : ∀ i, restrictPoints M₁.E.total (changeArrow (IsScalarTower.toAlgHom K F ℂ)) (p P₀ i) =
      B.expV (z i,t i))
    (D : SigmaExtension (Point ((markedShort a b).baseChange F)) F)
    (log : Point ((markedShort a b).baseChange F) → ℂ)
    (law : ∀ x, ρ (B.projC (log x)) = complexPointEmbedding (markedShort a b) F x)
    (realize : ∀ x y u, algebraMap F ℂ ((D.μ x y u).toMul : F) =
      sigmaMultiply C.S (log x) (log y) (log u))
    (hμ : ∀ i j a b, κ i j ⟨S i j a + S i j b - S i j (a+b), by
      change πT i j _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ₁ a) (φ₁ b) (φ₁ (mark i j)))
    (w : ∀ i, upperMarks i → ℂ) :
    let lift := fun i j => (D.sectionLift (φ₁ (mark i j)) (πT i j) (κ i j) (S i j) (hs i j) φ₁ (hμ i j)).comp (liftT i j)
    let vec := vector M₁ M₁ β β p
    let tor := fun (r : ZMod N) z (_ : Fin 2 → A₀) (b : Fin 2 → A₁) =>
      hpMarkedTor πT κ S hs (fun i j => liftT i j) r z (fun _ => b)
    let q := fun (i : I) (j : upperMarks i) => C.q (.inl i) j
    let V := fun i => D.coordinates (complexPointEmbedding (markedShort a b) F) ((chart (.inl i)).u) C.S log (fun x => (hu (.inl i) _).trans (law x))
      realize (chart (.inl i)).fwData.sigma (chart (.inl i)).exactness
    (∀ i j (x : TorsionCoords I N) (v : ℤ × ℤ), ((v.1 : ZMod N),(v.2 : ZMod N)) = x.1 i →
      (V i).value (φ₁ (mark i j)) (lift i j (basis.symm x).val) (B.Λ v / N) (q i j) =
        Complex.exp (-(B.quasi v * w i j) + ((x.2 ⟨(i,j.val),j.property⟩).val : ℂ) *
          (2 * Real.pi * Complex.I / N))) →
    (∀ i j, q i j = N • w i j) →
    (∀ i j, (V i).value (φ₁ (mark i j)) (lift i j Q) (z i / N) (q i j) =
      Complex.exp (centerExtend centerValue (.inl i) j / N - t i / N * q i j)) →

    let base := AddMonoidHom.pi π
    (∀ a', (basis a').1 = coordinateKilledBy N I β (torsionProjection N base a')) ∧
    ChainDoubleInput P₀ Q hQ basis β β idx (twistPeriods B.Λ B.quasi) (twistPeriods B.Λ B.quasi)
      (twistLiftColumns z t) centerValue (fun _ => C) (fun _ => B.periods) imag (fun _ => a) Y
      (markedShort a b) (markedShort a b) base mark φ₁ φ₁ vec tor (IsScalarTower.toAlgHom ℚ F ℂ) := by
  intro lift vec tor q V torsion div center base
  let W := markedShort a b
  let data : ∀ i : Idx, WindowChart C B.periods B.Λ B.quasi i (doubleGridCurve W W i) F :=
    fun i => match i with
    | .inl j => chart (.inl j)
    | .inr (false,j) => chart (.inr (false,j))
    | .inr (true,j) => chart (.inr (true,j))
  let sec : ∀ i : Idx, Point (((doubleGridCurve W W i).baseChange F).baseChange ℂ) → M₁.E.ambientPoints ℂ :=
    fun i => match i with
    | .inl _ => fun x => vectorLocalAtZero M₁.E M₁.e M₁.s (ρ.symm x)
    | .inr (false,_) => fun x => vectorLocalAtZero M₁.E M₁.e M₁.s (ρ.symm x)
    | .inr (true,_) => fun x => vectorLocalAtZero M₁.E M₁.e M₁.s (ρ.symm x)
  let inc := vectorPairMap M₁.E (algebraMap K ℂ) (fun _ => M₁.c)
  obtain ⟨moving,pure⟩ := M₁.rankStopMassAxisRead B b φ₁ inj compat deg ρ hcast β (p P₀) z t hR
  have ch (i : Idx) := (M₁.chainRootAxisLaw B b ρ (chart i).u (hu i)).2.1
  refine rankStopSectionChain M₁ P₀ Q hQ basis idx β (twistPeriods B.Λ B.quasi)
    (twistPeriods B.Λ B.quasi) z t centerValue (fun _ => B.Λ) (fun _ => B.quasi) ?_ W π proj φ₁
    (fun _ => C) (fun _ => B.periods) data imag (fun _ => a) Y hi (fun _ => hg) hY
    (fun i => (hq i).trans (hu (.inl i) _).symm)
    (fun i v => (hm v).trans (hu (.inl i) _).symm)
    (fun i v => (hm v).trans (hu (.inr (false,i)) _).symm)
    (fun i v => (hm v).trans (hu (.inr (true,i)) _).symm)
    marks mark markEq p hpV πeq πT κ S hs liftT projT hl section_map kernel_map inj hn ?_ he
    (T:=fun _ => M₁.E.ambientPoints ℂ) (fun _ => B.expV) sec (fun _ => inc)
    (fun _ => B.vertical) ?_ (fun _ => B.periodV) (fun _ => D) (fun _ => log)
    (fun i x => (hu (.inl i) _).trans (law x)) (fun _ => realize) hμ w torsion div center ?_
  · rintro (i|⟨(_ | _),j⟩) <;> rfl
  · rintro (i|i) j
    · exact (hu (.inl i) _).trans (hp i j)
    · exact Empty.elim j
  · intro i x y
    rw [hz]
    rcases i with i|⟨(_ | _),j⟩
    · exact ch (.inl i) x y
    · exact ch (.inr (false,j)) x y
    · exact ch (.inr (true,j)) x y
  · exact rankStopMassVectorInput M₁ M₁ P₀ Q basis idx hQ β β W W φ₁ φ₁ π p πeq mark
      (T:=fun _ => M₁.E.ambientPoints ℂ) (fun i x v => sec i x + inc (algebraMap F ℂ v))
      (fun i => B.expV (pureExtend (twistLiftColumns z t) i 0,pureExtend (twistLiftColumns z t) i 1))
      moving (fun _ => pure) (fun _ => pure)
#print axioms rankStopSectionChainActual
end
end Q484.JointCrystal

