import Q484.HeightComplex.PointGrid
import Q484.HeightFull.GridAffineValue
import Q484.HeightFull.GridExtensionOrbit

namespace Q484.Height.MarkedProjection
open Q484.HeightGrid WeierstrassCurve.Affine SigmaPeriods
noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
    (W : WeierstrassCurve.Affine K)
    {I : Type} {J : I → Type} {n : ℕ}
local notation "Pt" => Point (W.baseChange L)

def gridParameter (Q : Pt) : L := -2 * gridAffineX W Q / gridAffineY W Q

def gridPhysical (m N : ℕ) (Q : I → Pt) (P : ∀ i, J i → Pt)
    (B : I → L) (c : ∀ i, J i → L) : Values (F := L) J :=
  ⟨(m : L) / N,B,fun i => gridAffineX W (Q i),fun i => gridAffineY W (Q i),
    fun i j => gridAffineX W (P i j),fun i j => gridParameter W (P i j) * c i j⟩

theorem gridPhysicalValues (E : EllipticChart J) (A : FrameForms J n) (p : Fin n → ℂ)
    {f : ℂ → ℂ} (d : SlopeDisc E.S f E.X E.Y E.ζ ⊤)
    (u : ℂ →+ Point ((W.baseChange L).baseChange ℂ))
    (aff : ∀ t, E.S t ≠ 0 → ∃ he, u t = Point.some (E.X t) (E.Y t/2) he)
    (zeroes : ∀ z, E.S z = 0 ↔ u z = 0)
    (m N : ℕ) (Q : I → Pt) (P : ∀ i, J i → Pt) (B : I → L) (c : ∀ i, J i → L)
    (hx : A.x p = (m:ℂ)/N)
    (hq : ∀ i, u (A.z i p) = complexPointEmbedding W L (Q i))
    (hp : ∀ i j, u (E.q i j) = complexPointEmbedding W L (P i j))
    (good : ∀ i, Q i ≠ 0) (marks : ∀ i j, P i j ≠ 0)
    (del : ∀ i j, Q i ≠ P i j ∧ Q i ≠ -P i j)
    (hb : ∀ i, algebraMap L ℂ (B i) = A.t i p - E.ζ (A.z i p))
    (hs : ∀ i j, E.s i j = -2 * E.X (E.q i j) / E.Y (E.q i j))
    (hc : ∀ i j, algebraMap L ℂ (c i j) * sigmaInverse E.S (A.z i p) (E.q i j) =
        Complex.exp (A.γ i j p - A.t i p * E.q i j)) :
    GridValues (algebraMap L ℂ) (gridPhysical W m N Q P B c) A E p := by
  have h1 i := gridAffineXY W u aff zeroes (Q i) _ (hq i) (good i)
  have h2 i j := gridAffineXY W u aff zeroes (P i j) _ (hp i j) (marks i j)
  have h3 i j := (gridAffineValue W d u aff zeroes (Q i) _ (hq i) (good i)).2.2
    (P i j) _ (hp i j) (marks i j) (del i j).1 (del i j).2
  refine ⟨?_,hb,fun i => (h1 i).2.1,fun i => (h1 i).2.2,fun i j => (h2 i j).2.1,
    ?_,fun i => (h1 i).1,fun i j => (h3 i j).1,fun i j => (h3 i j).2⟩
  · change algebraMap L ℂ ((m:L)/N) = A.x p
    rw [map_div₀,map_natCast,map_natCast,hx]
  · intro i j
    refine gridSigmaRatio (h1 i).1 (E.hq i j) (h3 i j).1 ?_ (hc i j).symm
    change algebraMap L ℂ (gridParameter W (P i j) * c i j) = E.s i j * _
    rw [map_mul,gridParameter,map_div₀,map_mul,map_neg,map_ofNat,(h2 i j).2.1,
      (h2 i j).2.2,hs]

#print axioms gridPhysicalValues
end
end Q484.Height.MarkedProjection
