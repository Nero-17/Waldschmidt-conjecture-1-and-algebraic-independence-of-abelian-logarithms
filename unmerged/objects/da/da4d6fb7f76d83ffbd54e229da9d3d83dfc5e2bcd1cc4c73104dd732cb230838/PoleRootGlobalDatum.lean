import Q484.HeightFull.GridRootTorsionLift
import Q484.HeightFull.GridRootGlobal
import Q484.HeightFull.GridCenterValues
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
namespace Q484.Height.MarkedProjection
open Q484.HeightGrid WeierstrassCurve.Affine SigmaPeriods Q484.Crystal Q484.Mixed ComplexFactor Q484.FourierCut
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
    {I : Type} [LinearOrder I] {n N : ℕ} [NeZero N]
    {G₀ B₀ : Over (Spec (.of K))} [GrpObj G₀] [IsCommMonObj G₀] [GrpObj B₀] [IsCommMonObj B₀]
    (datum : MarkedProjectionData G₀ B₀ L (upperMarks (I := I)))
local notation "U" => schemePoints G₀ (Over.mk (fieldSpecMap K L))
local notation "H" => schemePoints B₀ (Over.mk (fieldSpecMap K L))
local notation "W" => datum.curve
local notation "basePt" => datum.base
local notation "mark" => datum.marks
local notation "Pt" => Point (datum.curve.baseChange L)
local notation "Idx" => (I ⊕ (Bool × Fin 2))
local notation "Lab" => Labels (upperMarks (I := I))
theorem hpRootGlobalDatum (E : EllipticChart Lab) (φ : H →+ Pt)
    (D : SigmaExtension Pt L) (u : ℂ →+ Point ((datum.curve.baseChange L).baseChange ℂ))
    {Λ quasi : ℤ × ℤ →+ ℂ} (V : D.model.Coordinates (complexPointEmbedding W L) u Λ quasi)
    (liftT : ∀ i j, U →+ D.Point (φ (MarkedProjection.marks mark i j)))
    (projT : ∀ (i : I) (j : upperMarks i) v, D.model.π (φ (mark i j)) (liftT (.inl i) j v) = φ (basePt v i))
    (ker : ∀ x, (∀ i, basePt x i = 0) → (∀ (i : I) (j : upperMarks i), liftT (.inl i) j x = 0) →
      ∃! y, (∀ i, basePt y i = 0) ∧ (∀ (i : I) (j : upperMarks i), liftT (.inl i) j y = 0) ∧ N • y = x)
    (sur : ∀ (a : I → H) (b : ∀ i j, D.Point (φ (mark i j))),
      (∀ i j, D.model.π (φ (mark i j)) (b i j) = φ (a i)) →
      ∃ x, (∀ i, basePt x i = a i) ∧ ∀ (i : I) (j : upperMarks i), liftT (.inl i) j x = b i j)
    (q p : U) (div : N • q = p) (z t : I → ℂ) (central : PairIndex I → ℂ)
    (hp : ∀ i j, u (E.q (.inl i) j) = complexPointEmbedding W L (φ (mark i j)))
    (hq : ∀ i, complexPointEmbedding W L (φ (basePt q i)) = u (z i / N))
    (r : Lˣ) (hr : IsPrimitiveRoot (r : L) N)
    (base : ∀ (i : I) (j : upperMarks i),
      V.value (φ (mark i j)) (liftT (.inl i) j p) (z i) (E.q (.inl i) j) =
        Complex.exp (centerExtend central (.inl i) j - t i * E.q (.inl i) j)) :
    ∃ q' : U, N • q' = p ∧
      (∀ i, complexPointEmbedding W L (φ (basePt q' i)) = u (z i / N)) ∧
      ∀ (i : I) (j : upperMarks i),
        V.value (φ (mark i j)) (liftT (.inl i) j q') (z i / N) (E.q (.inl i) j) =
          Complex.exp (centerExtend central (.inl i) j / N - t i / N * E.q (.inl i) j) := by
  let f (i : I) : U →+ H := by
    letI := datum.isMon i
    exact mapFieldPoints (datum.baseMap i)
  let j (a : PairIndex I) : upperMarks a.val.1 := ⟨a.val.2,a.property⟩
  obtain ⟨_,surT⟩ := gridRootTorsionLift N D.model (fun a : PairIndex I => φ (mark a.val.1 (j a))) φ f
    (fun a => liftT (.inl a.val.1) (j a)) (by
      intro x hx ht
      obtain ⟨y,⟨hy,hy',he⟩,hu⟩ := ker x hx (fun i l => ht ⟨(i,l.val),l.property⟩)
      exact ⟨y,⟨hy,fun t => hy' _ (j t),he⟩,
        fun z hz => hu z ⟨hz.1,fun i l => hz.2.1 ⟨(i,l.val),l.property⟩,hz.2.2⟩⟩) (by
      intro a b h
      obtain ⟨x,hx,hy⟩ := sur a (fun i l => b ⟨(i,l.val),l.property⟩)
        (fun i l => h ⟨(i,l.val),l.property⟩)
      exact ⟨x,hx,fun t => hy _ (j t)⟩)
  obtain ⟨q',hd,he,hb⟩ := gridRootGlobal V N r hr (fun a : PairIndex I => φ (mark a.val.1 (j a))) φ f
    (fun a => liftT (.inl a.val.1) (j a)) (fun a => projT _ (j a)) surT q p div z t
    (fun a => E.q (.inl a.val.1) (j a)) central (fun a => (hp _ (j a)).symm)
    hq (fun a => base _ (j a))
  refine ⟨q',hd,fun i => ?_,hb⟩
  exact (congrArg (fun x => complexPointEmbedding W L (φ x)) (he i)).trans (hq i)
#print axioms hpRootGlobalDatum
end
end Q484.Height.MarkedProjection
