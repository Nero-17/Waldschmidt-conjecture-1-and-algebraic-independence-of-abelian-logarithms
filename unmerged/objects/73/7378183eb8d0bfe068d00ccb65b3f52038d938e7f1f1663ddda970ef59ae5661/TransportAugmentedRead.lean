import Q484.CrystalFull.TransportPDSeries
import Q484.CrystalFull.TransportStandardSource
namespace Q484.CrystalFull
open Q484.Crystal Polynomial KaehlerDifferential
universe u
set_option maxHeartbeats 5500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
variable {R : Type u} [CommRing R] {D₀ : Ideal R} {g : DividedPowers D₀}
    {N q : ℕ} {A W : WeierstrassCurve.Affine R} [A.IsElliptic] [W.IsElliptic]

def standardAugmentedRead (P : TraceFrobAction g N A W q) (v w : R × R) : Prop :=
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
    ∃ (f : ℕ →₀ pdAffineIntersection A) (b : A.CoordinateRing × pdInfinityRing A),
    pdDiff f + PDSeries.truncEmbed pos hs (traceTruncForm hs (H.atlas.path k) ω) = 0 ∧
    pdEvaluate d (H.atlas.ev k i (AdjoinRoot.root _)) f = P.cover.both.f i z.2 ∧
    ((P.cover.left.pull P.start z.1.1,P.cover.right.pull P.stop z.1.2),
      pdEvaluate d (H.atlas.ev k j (AdjoinRoot.root _)) f) - ((traceTransportBasis A).vector w).val =
        kahlerTotalD R A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A) b

theorem pdConstantEndpoint {U : Type*} [CommRing U] {I : Ideal U} (d : DividedPowers I)
    {x y : U} (hx : x ∈ I) (hy : y ∈ I) (f : ℕ →₀ U) (h : pdDiff f = 0) :
    pdEvaluate d x f = pdEvaluate d y f := by
  have e : f = pdExpansion 0 (C (f 0)) := by
    ext m
    cases m with
    | zero => simp [pdExpansion_apply]
    | succ m =>
      have hm : f (m+1) = 0 := DFunLike.congr_fun h m
      simp [hm,pdExpansion_apply]
  calc
    _ = pdEvaluate d x (pdExpansion 0 (C (f 0))) := congrArg (pdEvaluate d x) e
    _ = pdEvaluate d y (pdExpansion 0 (C (f 0))) := by
      rw [pdEvaluate_expansion d hx,pdEvaluate_expansion d hy,eval_C,eval_C]
    _ = _ := congrArg (pdEvaluate d y) e.symm

theorem standardAugmentedRead.read (P : TraceFrobAction g N A W q) (v w : R × R)
    (src : standardAugmentedRead P v w) : standardPDRead P v w := by
  apply standardPDSource.read P v w
  unfold standardPDSource
  intro z i j ω K d pos hs H k F J eK eg hF hz hc u
  obtain ⟨f,b,hdf,hi,hb⟩ := src K d pos hs H k eK eg
  have hJ : pdDiff J = PDSeries.embed F := by
    ext m
    rw [pdDiff_apply,hc,PDSeries.embed_apply]
  change pdDiff f + PDSeries.truncEmbed pos hs (traceTruncForm hs (H.atlas.path k) ω) = 0 at hdf
  rw [hF,PDSeries.truncEmbed_mk] at hdf
  have same := pdConstantEndpoint d (H.atlas.mem k i) (H.atlas.mem k j) (f+J)
    (by rw [map_add,hJ,hdf])
  rw [map_add,map_add,hi] at same
  have e : P.cover.both.f i z.2 - u = pdEvaluate d (H.atlas.ev k j (AdjoinRoot.root _)) f := by
    unfold u
    rw [sub_sub_eq_add_sub]
    exact sub_eq_iff_eq_add.mpr same
  exact ⟨b,by rw [e]; exact hb⟩

#print axioms standardAugmentedRead.read
end Q484.CrystalFull

