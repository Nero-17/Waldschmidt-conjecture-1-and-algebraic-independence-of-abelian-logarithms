import Q484.CrystalFull.TransportMixedPull
import Q484.CrystalFull.TransportMixedEdgeConst
import Q484.CrystalFull.TransportMixedPath
import Q484.CrystalFull.TransportMixedBoundary
namespace Q484.CrystalFull
open Q484.Crystal Polynomial KaehlerDifferential
universe u
set_option maxHeartbeats 5500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true

noncomputable section
variable {R U B : Type u} [CommRing R] [CommRing U] [CommRing B]
  [Algebra R U] [Algebra R B] 
  {I : Ideal U} {d : DividedPowers I} {N : ℕ} {L : Type u}
  {E : PrimitiveSystem R B U L} {pos : 0 < N} {hs : (N : U) = 0}


structure MixedPathData (H : TraceChartSystem E I d pos hs) (k i j : L)
    (c : B) (ω : Ω[B⁄R]) (eij : U) where
  D : Type u
  [comm : CommRing D]
  [ud : Algebra U D]
  [rd : Algebra R D]
  [tower : IsScalarTower R U D]
  repr : D →ₗ[U] (ℕ →₀ U)
  φ : AdjoinRoot (X^N : U[X]) →ₐ[U] D
  ev : ∀ x : U, x ∈ I → D →ₐ[U] U
  hev : ∀ x hx, ev x hx (φ (AdjoinRoot.root _)) = x
  eval_repr : ∀ x hx z, pdEvaluate d x (repr z) = ev x hx z
  edgeD : (B →ₐ[R] D) → (B →ₐ[R] D) → D
  edge : (B →ₐ[R] U) → (B →ₐ[R] U) → U
  nat : ∀ x hx a b, ev x hx (edgeD a b) =
      edge (((ev x hx).restrictScalars R).comp a) (((ev x hx).restrictScalars R).comp b)
  diag : edge (E.f i) (E.f i) = E.f i c
  δ : Derivation U D D
  hroot : δ (φ (AdjoinRoot.root _)) = 1
  hshift : ∀ x, pdDiff (repr x) = repr (δ x)
  closed : δ (edgeD ((IsScalarTower.toAlgHom R U D).comp (E.f i))
      ((φ.restrictScalars R).comp (H.atlas.path k))) + (transportMixedPullExists (δ.restrictScalars R) ((φ.restrictScalars R).comp (H.atlas.path k))).choose ω = 0
  right : edge (E.f i) (E.f j) = eij

theorem MixedPathData.read {H : TraceChartSystem E I d pos hs} {k i j : L}
    {c : B} {ω : Ω[B⁄R]} {eij : U} (M : MixedPathData H k i j c ω eij) :
    ∃ f : ℕ →₀ U,
      pdDiff f + PDSeries.truncEmbed pos hs (traceTruncForm hs (H.atlas.path k) ω) = 0 ∧
      pdEvaluate d (H.atlas.ev k i (AdjoinRoot.root _)) f = E.f i c ∧
      pdEvaluate d (H.atlas.ev k j (AdjoinRoot.root _)) f = eij := by
  letI := M.comm
  letI := M.ud
  letI := M.rd
  letI := M.tower
  rw [← M.right]
  exact transportMixedPath H k i j M.repr M.φ M.ev M.hev M.eval_repr M.edgeD M.edge
    M.nat c M.diag M.δ M.hroot M.hshift (transportMixedEdgeConst M.repr M.φ M.ev M.hev M.eval_repr) _
      (transportMixedPullExists (M.δ.restrictScalars R) ((M.φ.restrictScalars R).comp (H.atlas.path k))).choose_spec ω M.closed
end
variable {R : Type u} [CommRing R] {D₀ : Ideal R} {g : DividedPowers D₀}
    {N q : ℕ} {A W : WeierstrassCurve.Affine R} [A.IsElliptic] [W.IsElliptic]

def standardMixedRead (P : TraceFrobAction g N A W q) (v w : R × R) : Prop :=
  let z := ((traceTransportBasis W).vector v).val
  let i := P.cover.l P.start
  let j := P.cover.r P.stop
  let ω := KaehlerDifferential.map R R (pdInfinityRing W) (pdAffineIntersection W) z.1.2
  ∀ (K : Ideal (pdAffineIntersection A)) (d : DividedPowers K)
    (pos : 0 < N) (hs : (N : pdAffineIntersection A) = 0)
    (H : TraceChartSystem P.cover.both K d pos hs)
    (k : TraceFrobU D₀ A W q ⊕ TraceFrobV D₀ A W q),

    K = D₀.map (algebraMap R (pdAffineIntersection A)) →
    g.IsDPMorphism d (algebraMap R (pdAffineIntersection A)) →

    ∃ (eij : pdAffineIntersection A)
      (closed : kahlerTotalNext R A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A)
      ((P.cover.left.pull P.start z.1.1,P.cover.right.pull P.stop z.1.2),eij) = 0),
    (curveCechForms R A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A)).symm
      (Submodule.Quotient.mk ⟨((P.cover.left.pull P.start z.1.1,
        P.cover.right.pull P.stop z.1.2),eij),closed⟩) = (traceTransportBasis A).equiv w ∧
      Nonempty (MixedPathData H k i j z.2 ω eij)

theorem standardMixedRead.read (P : TraceFrobAction g N A W q) (v w : R × R)
    (m : standardMixedRead P v w) : standardAugmentedRead P v w := by
  unfold standardAugmentedRead
  intro z i j ω K d pos hs H k hK hd
  obtain ⟨eij,hc,hw,⟨data⟩⟩ := m K d pos hs H k hK hd
  obtain ⟨f,df,fi,fj⟩ := data.read
  obtain ⟨b,hb⟩ := mixedBoundary P v w eij hc hw
  exact ⟨f,b,df,fi,by rw [fj]; exact hb⟩
#print axioms standardMixedRead.read
end Q484.CrystalFull
