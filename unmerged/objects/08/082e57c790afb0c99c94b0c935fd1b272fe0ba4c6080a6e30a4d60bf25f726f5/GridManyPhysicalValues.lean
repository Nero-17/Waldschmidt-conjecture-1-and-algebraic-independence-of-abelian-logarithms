import Q484.HeightFull.GridPhysicalValues
import Q484.HeightComplex.PointManyGrid
namespace Q484.Height.MarkedProjection
open Q484.HeightGrid WeierstrassCurve.Affine SigmaPeriods
noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
    {I : Type} {J : I → Type} {n : ℕ}
    (W : I → WeierstrassCurve.Affine K)
def gridManyPhysical (m N : ℕ) (Q : ∀ i, Point ((W i).baseChange L)) (P : ∀ i, J i → Point ((W i).baseChange L))
    (B : I → L) (c : ∀ i, J i → L) : Values (F := L) J :=
  ⟨(m : L) / N,B,fun i => gridAffineX (W i) (Q i),fun i => gridAffineY (W i) (Q i),
    fun i j => gridAffineX (W i) (P i j),fun i j => gridParameter (W i) (P i j) * c i j⟩

theorem gridManyPhysicalValues (E : I → EllipticChart J) (A : FrameForms J n) (p : Fin n → ℂ)
    {f : I → ℂ → ℂ} (d : ∀ i, SlopeDisc (E i).S (f i) (E i).X (E i).Y (E i).ζ ⊤)
    (u : ∀ i, ℂ →+ Point (((W i).baseChange L).baseChange ℂ))
    (aff : ∀ i t, (E i).S t ≠ 0 → ∃ he, u i t = Point.some ((E i).X t) ((E i).Y t/2) he)
    (zeroes : ∀ i z, (E i).S z = 0 ↔ u i z = 0)
    (m N : ℕ) (Q : ∀ i, Point ((W i).baseChange L)) (P : ∀ i, J i → Point ((W i).baseChange L)) (B : I → L) (c : ∀ i, J i → L)
    (hx : A.x p = (m:ℂ)/N)
    (hq : ∀ i, u i (A.z i p) = complexPointEmbedding (W i) L (Q i))
    (hp : ∀ i j, u i ((E i).q i j) = complexPointEmbedding (W i) L (P i j))
    (good : ∀ i, Q i ≠ 0) (marks : ∀ i j, P i j ≠ 0)
    (del : ∀ i j, Q i ≠ P i j ∧ Q i ≠ -P i j)
    (hb : ∀ i, algebraMap L ℂ (B i) = A.t i p - (E i).ζ (A.z i p))
    (hs : ∀ i j, (E i).s i j = -2 * (E i).X ((E i).q i j) / (E i).Y ((E i).q i j))
    (hc : ∀ i j, algebraMap L ℂ (c i j) * sigmaInverse (E i).S (A.z i p) ((E i).q i j) =
        Complex.exp (A.γ i j p - A.t i p * (E i).q i j)) :
    GridManyValues (algebraMap L ℂ) (gridManyPhysical W m N Q P B c) A E p := by
  have h1 i := gridAffineXY (W i) (u i) (aff i) (zeroes i) (Q i) _ (hq i) (good i)
  have h2 i j := gridAffineXY (W i) (u i) (aff i) (zeroes i) (P i j) _ (hp i j) (marks i j)
  have h3 i j := (gridAffineValue (W i) (d i) (u i) (aff i) (zeroes i) (Q i) _ (hq i) (good i)).2.2
    (P i j) _ (hp i j) (marks i j) (del i j).1 (del i j).2
  refine ⟨?_,hb,fun i => (h1 i).2.1,fun i => (h1 i).2.2,fun i j => (h2 i j).2.1,
    ?_,fun i => (h1 i).1,fun i j => (h3 i j).1,fun i j => (h3 i j).2⟩
  · change algebraMap L ℂ ((m:L)/N) = A.x p
    rw [map_div₀,map_natCast,map_natCast,hx]
  · intro i j
    refine gridSigmaRatio (h1 i).1 ((E i).hq i j) (h3 i j).1 ?_ (hc i j).symm
    change algebraMap L ℂ (gridParameter (W i) (P i j) * c i j) = (E i).s i j * _
    rw [map_mul,gridParameter,map_div₀,map_mul,map_neg,map_ofNat,(h2 i j).2.1,
      (h2 i j).2.2,hs]

#print axioms gridManyPhysicalValues
end
end Q484.Height.MarkedProjection


