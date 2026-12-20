import Q484.HeightFull.MarkedCentralGround
import Q484.HeightFull.MarkedCentralTower
import Q484.HeightFull.LineKernel
import Q484.HeightComplex.MarkedTorBase
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Geometry IntegralTorus ComplexFactor MarkedProjection Q484.Crystal Q484.Mixed
variable {K I : Type} [Field K] [LinearOrder I]
    {G B : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
local notation "O" => Over.mk (𝟙 (Spec (CommRingCat.of K)))

set_option maxHeartbeats 2000000 in
theorem markedCentralUniversal (Rstar : schemePoints G O) (base : I → (G ⟶ B))
    {T : ∀ i, upperMarks i → Over (Spec (.of K))} [∀ i j, GrpObj (T i j)] [∀ i j, IsCommMonObj (T i j)]
    (incT : ∀ i j, IntegralTorus.schemeTorus K Unit ⟶ T i j) (lT : ∀ i j, G ⟶ T i j)
    [∀ i j, IsMonHom (lT i j)] (f : ∀ i j, T i j ⟶ B) [∀ i j, IsMonHom (f i j)]
    (ker : ∀ i j, IsPullback (incT i j) (lineBase _) (f i j) 1)
    (proj : ∀ i j, lT i j ≫ f i j = base i)
    (Op : ∀ i, upperMarks i → Over (Spec (.of K))) (incl : ∀ i j, Op i j ⟶ B)
    [∀ i j, Mono (incl i j)] (secT : ∀ i j, Op i j ⟶ T i j) (hs : ∀ i j, secT i j ≫ f i j = incl i j)
    (point : ∀ i j, ∃ u : O ⟶ Op i j, u ≫ incl i j = Rstar.toMul ≫ base i) 
    (emb : K →+* ℂ) (E : EllipticChart (Labels (upperMarks (I := I))))
    {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods E.S Λ quasi) (z t : I → ℂ) :
    ∃ central : PairIndex I → ℂ, ∀ {F : Type} [Field F] [Algebra K F]
      (sigMap : F →+* ℂ), (∀ x, sigMap (algebraMap K F x) = emb x) →
      ∀ (datum : MarkedProjectionData G B F (upperMarks (I := I))) (hb : datum.baseMap = base)
    (piT : ∀ i j, schemePoints (T i j) (Over.mk (fieldSpecMap K F)) →+ (schemePoints B (Over.mk (fieldSpecMap K F))))
    (κ : ∀ i j, (piT i j).ker ≃+ Additive Fˣ)

    (hiT : ∀ i j a, ((κ i j).symm a).val.toMul = IntegralTorus.unitPoint K F Unit (fun _ => a) ≫ incT i j)

    (proj : ∀ i j z, piT i j (mapFieldPoints (lT i j) z) = datum.base z i)
    (S : ∀ i j, (schemePoints B (Over.mk (fieldSpecMap K F))) → schemePoints (T i j) (Over.mk (fieldSpecMap K F))) (hsT : ∀ i j b, piT i j (S i j b) = b)


    (chartT : ∀ i j b, b ≠ 0 → b ≠ datum.marks i j → b ≠ -datum.marks i j →
       ∃ u : (Over.mk (fieldSpecMap K F)) ⟶ Op i j, u ≫ incl i j = b.toMul ∧ u ≫ secT i j = (S i j b).toMul)
    (good : Good (datum.base (restrictPoints G (fieldPointArrow K F) Rstar)) datum.marks)
    (N : ℕ) (i : I) (j : upperMarks i),
      sigMap (hpMarkedTor piT κ S hsT (fun i j => mapFieldPoints (lT i j))
        (0 : ZMod N) (restrictPoints G (fieldPointArrow K F) Rstar) 0 (.inl i) j) *
        sigmaInverse E.S (z i) (E.q (.inl i) j) =
        Complex.exp (centerExtend central (.inl i) j - t i * E.q (.inl i) j) := by
  obtain ⟨a,ha⟩ := markedCentralGround Rstar base incT lT f ker proj Op incl secT hs point
  obtain ⟨central,hcentral⟩ := markedCentralTower emb a E h z t
  refine ⟨central,?_⟩
  intro F fld alg sigMap hsigMap datum hb piT κ hiT pr S hsT chartT good N
  subst base
  exact hcentral sigMap hsigMap piT κ S hsT (fun i j => mapFieldPoints (lT i j)) _
    (datum.markedTorBase Rstar piT κ incT hiT lT pr S hsT Op incl secT chartT a ha good) (0 : ZMod N) 0

#print axioms markedCentralUniversal
end Q484.Height



