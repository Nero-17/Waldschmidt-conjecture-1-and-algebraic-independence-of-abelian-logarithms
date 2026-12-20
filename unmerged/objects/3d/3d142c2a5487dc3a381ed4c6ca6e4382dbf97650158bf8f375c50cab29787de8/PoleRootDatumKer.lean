import Q484.HeightFull.GridRootTorsionLift
import Q484.HeightComplex.PoleRootBasisKer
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
theorem hpRootDatumKer (E : EllipticChart Lab) (φ : H →+ Pt)
    (D : SigmaExtension Pt L) (u : ℂ →+ Point ((datum.curve.baseChange L).baseChange ℂ))
    {Λ quasi : ℤ × ℤ →+ ℂ} (V : D.model.Coordinates (complexPointEmbedding W L) u Λ quasi)
    (liftT : ∀ i j, U →+ D.Point (φ (MarkedProjection.marks mark i j)))
    (projT : ∀ (i : I) (j : upperMarks i) v, D.model.π (φ (mark i j)) (liftT (.inl i) j v) = φ (basePt v i))
    (ker : ∀ x, (∀ i, basePt x i = 0) → (∀ (i : I) (j : upperMarks i), liftT (.inl i) j x = 0) →
      ∃! y, (∀ i, basePt y i = 0) ∧ (∀ (i : I) (j : upperMarks i), liftT (.inl i) j y = 0) ∧ N • y = x)
    (sur : ∀ (a : I → H) (b : ∀ i j, D.Point (φ (mark i j))),
      (∀ i j, D.model.π (φ (mark i j)) (b i j) = φ (a i)) →
      ∃ x, (∀ i, basePt x i = a i) ∧ ∀ (i : I) (j : upperMarks i), liftT (.inl i) j x = b i j)
    (β : killedBy N H ≃+ ZMod N × ZMod N) (root : ZMod N ≃+ killedBy N (Additive Lˣ))
    (hβ : ∀ v : ℤ × ℤ, complexPointEmbedding W L
      (φ (β.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val) = u (Λ v / N))
    (hroot : algebraMap L ℂ ((root 1).val.toMul : L) = Complex.exp (2 * Real.pi * Complex.I / N))
    (q : ∀ i : I, upperMarks i → Pt) (w : ∀ i, Lab i → ℂ)
    (hp : ∀ i j, u (E.q (.inl i) j) = complexPointEmbedding W L (φ (mark i j)))
    (hwq : ∀ i j, complexPointEmbedding W L (q i j) = u (w (.inl i) j))
    (hw : ∀ i j, E.q i j = N • w i j) :
    ∃ basis : killedBy N U ≃+ TorsionCoords I N,
    (∀ x i, basePt (basis.symm x).val i = (β.symm (x.1 i)).val) ∧
    (∀ z : killedBy N U, (basis z).1 = 0 → ∀ (i : I) (j : upperMarks i),
      liftT (.inl i) j z.val = D.model.j (φ (mark i j)) (root ((basis z).2 ⟨(i,j.val),j.property⟩)).val) ∧
    ∀ (i : I) (j : upperMarks i) (r : TorsionCoords I N) (v : ℤ × ℤ),
      ((v.1 : ZMod N),(v.2 : ZMod N)) = r.1 i →
      V.value (φ (mark i j)) (liftT (.inl i) j (basis.symm r).val) (Λ v / N) (E.q (.inl i) j) =
        Complex.exp (-(quasi v * w (.inl i) j) + ((r.2 ⟨(i,j.val),j.property⟩).val : ℂ) *
          (2 * Real.pi * Complex.I / N)) := by
  let f (i : I) : U →+ H := by
    letI := datum.isMon i
    exact mapFieldPoints (datum.baseMap i)
  let j (a : PairIndex I) : upperMarks a.val.1 := ⟨a.val.2,a.property⟩
  have hq (i : I) (l : upperMarks i) : N • q i l = φ (mark i l) := by
    apply complexPointEmbedding_injective W L
    rw [map_nsmul,hwq,← hp,hw,map_nsmul]
  obtain ⟨injT,surT⟩ := gridRootTorsionLift N D.model (fun a : PairIndex I => φ (mark a.val.1 (j a))) φ f
    (fun a => liftT (.inl a.val.1) (j a)) (by
      intro x hx ht
      obtain ⟨y,⟨hy,hy',he⟩,hu⟩ := ker x hx (fun i l => ht ⟨(i,l.val),l.property⟩)
      exact ⟨y,⟨hy,fun t => hy' _ (j t),he⟩,
        fun z hz => hu z ⟨hz.1,fun i l => hz.2.1 ⟨(i,l.val),l.property⟩,hz.2.2⟩⟩) (by
      intro a b h
      obtain ⟨x,hx,hy⟩ := sur a (fun i l => b ⟨(i,l.val),l.property⟩)
        (fun i l => h ⟨(i,l.val),l.property⟩)
      exact ⟨x,hx,fun t => hy _ (j t)⟩)
  have main := hpRootBasisKer N D.model (fun a : PairIndex I => φ (mark a.val.1 (j a))) φ f
    (fun a => liftT (.inl a.val.1) (j a)) (fun a => projT _ (j a))
    injT (fun a b ha hb h => surT a b h ha hb)
    β root V hβ hroot (fun a => q _ (j a)) (fun a => w (.inl a.val.1) (j a))
    (fun a => E.q (.inl a.val.1) (j a)) (fun a => hq _ (j a)) (fun a => hwq _ (j a))
    (fun a => hw (.inl a.val.1) (j a))
  obtain ⟨basis,row,kerT,center⟩ := main
  exact ⟨basis,row,fun x hx i l => kerT x hx ⟨(i,l.val),l.property⟩,fun i l r => center r ⟨(i,l.val),l.property⟩⟩
#print axioms hpRootDatumKer
end
end Q484.Height.MarkedProjection



