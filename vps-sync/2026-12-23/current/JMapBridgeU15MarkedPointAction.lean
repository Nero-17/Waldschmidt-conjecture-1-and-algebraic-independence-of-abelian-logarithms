import Q484Recovery052
import Q484.CrystalFull.TransportPowerKillRational

namespace Q484.CrystalFull
open Filter Q484.Crystal MvPolynomial IsLocalRing
set_option maxHeartbeats 4800000

-- U15comm, TeX 2860–63: specialize D, U, b and the marks x to the same
-- reduction as recovery052. Supply the actual residue Frobenius coordinates,
-- fixed reduced coefficients and graph extension on the denominator locus.
-- The endomorphism-level identification remains with U15comm.
theorem u15MarkedPointAction {R : Type*} [CommRing R] [IsLocalRing R]
    [DecidableEq (ResidueField R)]
    (D : WeierstrassCurve (ResidueField R)) [D.toAffine.IsElliptic]
    [Infinite D.toAffine.Point] (U : Bool × Bool → MvPolynomial Bool R)
    (b : AddMonoid.End D.toAffine.Point)
    (gb : represents D (MvPolynomial.map (residue R) ∘ U) b)
    {I : Type*} [Finite I] (x : I → D.toAffine.Point)
    (σ : AddMonoid.End D.toAffine.Point) (inj : Function.Injective σ)
    (p n : ℕ) [Fact p.Prime] [CharP (ResidueField R) p]
    (coords : ∀ z : D.toAffine.Point, z ≠ 0 → ∀ j,
      affineCoords D.toAffine (σ z) j = (affineCoords D.toAffine z j)^(p^n))
    (fixed : ∀ t m, residue R ((U t).coeff m) = (residue R ((U t).coeff m))^(p^n)) :
    let good := fun z : D.toAffine.Point => z ≠ 0 ∧ b z ≠ 0 ∧ ∀ j : Bool,
      eval (affineCoords D.toAffine z) (MvPolynomial.map (residue R) (U (true,j))) ≠ 0 ∧
      ∀ t : Bool → R, affineCoords D.toAffine z = residue R ∘ t →
        IsUnit (eval t (U (true,j)))
    let graph := fun z => onGraph D.toAffine
      (fun j => MvPolynomial.map (residue R) (U (false,j)))
      (fun j => MvPolynomial.map (residue R) (U (true,j))) z (b z)
    (∀ z, good z → graph z) →
    (∀ z, b (σ z) = σ (b z)) ∧
    ∃ y w : D.toAffine.Point, (good y ∧ graph y) ∧ (good w ∧ graph w) ∧
      (∀ i, good (x i + w) ∧ graph (x i + w)) ∧
      (∀ z, (good (z+y) ∧ graph (z+y)) ∨ (good (z+w) ∧ graph (z+w))) ∧
      (PrimeSpectrum.basicOpen (pdFx D.toAffine) : Set (PrimeSpectrum D.toAffine.CoordinateRing)) ∪
        (PrimeSpectrum.basicOpen (pdFy D.toAffine) : Set (PrimeSpectrum D.toAffine.CoordinateRing)) = Set.univ := by
  intro good graph compat
  have dense : ∀ᶠ z in cofinite, graph z := gb
  have both : ∀ᶠ z in cofinite, graph (σ z) := inj.tendsto_cofinite.eventually dense
  have commute : ∀ᶠ z in cofinite, b (σ z) = σ (b z) := by
    filter_upwards [dense,both] with z hz hs
    have ne : σ (b z) ≠ 0 := fun h => (show b z ≠ 0 from hz.2.2.1) (inj (h.trans (map_zero σ).symm))
    apply affineCoords_inj D.toAffine hs.2.2.1 ne
    funext j
    rw [coords (b z) hz.2.2.1 j]
    have h₁ := (eq_div_iff (hz.2.1 j)).mp (hz.2.2.2 j)
    have h₂ := (eq_div_iff (hs.2.1 j)).mp (hs.2.2.2 j)
    have hd := isUnit_iff_ne_zero.mpr (hz.2.1 j)
    simp only [MvPolynomial.eval_map] at h₁ h₂ hd
    exact transport_power_kill_fraction_coeff (p := p) (r := n) (residue R)
      (affineCoords D.toAffine z) (affineCoords D.toAffine (σ z))
      (U (false,j)) (U (true,j)) (U (false,j)) (U (true,j))
      (fixed (false,j)) (fixed (true,j)) (coords z hz.1) _ _ h₁ h₂ hd
  constructor
  · intro z
    have shift : Function.Injective (fun t : D.toAffine.Point => z + t) :=
      fun _ _ h => add_left_cancel h
    obtain ⟨t, ht, hzt⟩ := (commute.and (shift.tendsto_cofinite.eventually commute)).exists
    change b (σ (z + t)) = σ (b (z + t)) at hzt
    simp only [map_add,ht] at hzt
    exact add_right_cancel hzt
  · obtain ⟨y,w,hy,hw,marks,cover,opens⟩ := recovery052 D U b gb x
    have pair (z) (h : good z) : good z ∧ graph z := ⟨h,compat z h⟩
    exact ⟨y,w,pair y hy,pair w hw,fun i => pair _ (marks i),
      fun z => (cover z).imp (pair _) (pair _),opens⟩

end Q484.CrystalFull
