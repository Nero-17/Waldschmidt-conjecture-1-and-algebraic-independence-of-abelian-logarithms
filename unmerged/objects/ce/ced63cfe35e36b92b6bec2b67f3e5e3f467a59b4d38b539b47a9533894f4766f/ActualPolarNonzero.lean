import Q484.HeightFull.VectorPoleNonzero
import Q484.HeightFull.VectorCorrectedActual

namespace Q484.HeightFull
open Q484.Height Q484.HeightGrid Q484.Crystal Q484.Height.MarkedProjection Filter Topology

theorem actualPolarNonzero {A : Type} [AddCommGroup A]
    {S X Y ζ g : ℂ → ℂ} {Λ η : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S Λ η) (d : SlopeDisc S g X Y ζ ⊤)
    (L : PeriodPair) (u : ℂ →+ A) (zeroes : ∀ z, S z = 0 ↔ u z = 0)
    (lat : ∀ z, u z = 0 ↔ z ∈ L.lattice)
    (period : ∀ z, z ∈ L.lattice ↔ ∃ v, Λ v = z)
    (a b : ℤ × ℤ) (leg : Λ a * η b ≠ Λ b * η a)

    (v w : A → ℂ) (dv : ∀ z, u z ≠ 0 → DifferentiableAt ℂ (fun t => v (u t)) z)
    (dw : AnalyticAt ℂ (fun t => w (u t)) 0)
    (glue : ∀ᶠ z in 𝓝[≠] (0 : ℂ), v (u z) - w (u z) = 1 / (-2*X z/Y z)) : False := by
  have quasi (v) (z) (hz : z ∉ L.lattice) : ζ (z + Λ v) = ζ z + η v := by
    obtain ⟨k,hk,hs⟩ := h.shift v
    have hn : S z ≠ 0 := mt (fun e => (lat z).mp ((zeroes z).mp e)) hz
    have hn' : S (z + Λ v) ≠ 0 := by
      rw [hs]
      exact mul_ne_zero (mul_ne_zero hk (Complex.exp_ne_zero _)) hn
    have left := (d.ds _ trivial hn').comp z ((hasDerivAt_id' z).add_const (Λ v))
    have right := ((((hasDerivAt_id' z).const_mul (η v)).cexp).const_mul k).mul
      (d.ds z trivial hn)
    change HasDerivAt (fun x => S (x + Λ v)) _ z at left
    rw [show (fun x => S (x + Λ v)) = _ from funext hs] at left
    have e := left.unique right
    apply mul_right_cancel₀ hn'
    rw [mul_one] at e
    rw [e,hs]
    ring
  refine vectorPoleNonzero L Λ η period a b leg ζ (fun z => v (u z))
    (fun z => 1 / (-2*X z/Y z)) ?_ ?_ quasi ?_ (vectorZetaPole d h.simple) ⟨_,dw,?_⟩
  · exact fun z hz => d.dz z trivial (mt (fun e => (lat z).mp ((zeroes z).mp e)) hz)
  · exact fun z hz => dv z (mt (lat z).mp hz)
  · intro k z _
    rw [map_add,(lat _).mpr ((period _).mpr ⟨k,rfl⟩),add_zero]
  · filter_upwards [glue] with z hz
    rw [← hz, sub_sub_cancel]

#print axioms actualPolarNonzero
end Q484.HeightFull



