import JPHeightOverlap
import JQHeightFactor
namespace Q484.Height.SegreChart
open MvPolynomial
variable {I J : Type} {K : Type} [Field K] {a : I} {b : J}
  [DecidableEq I] [DecidableEq J] {R : Type} [CommRing R] [Algebra K R]
variable (f : MvPolynomial ({i : I // i ≠ a} ⊕ {j : J // j ≠ b}) K →ₐ[K] R) (c : I) (d : J)
-- Q484 TeX 840,918. Coordinate pullback on the principal open of the first chart.
noncomputable def chartAwayEval : MvPolynomial ({i : I // i ≠ a} ⊕ {j : J // j ≠ b}) K →ₐ[K] Localization.Away (overlapValue a b f c d) :=
  (IsScalarTower.toAlgHom K R (Localization.Away (overlapValue a b f c d))).comp f

theorem chartAwayUnit : IsUnit (overlapValue a b (chartAwayEval f c d) c d) := by
  let x := overlapValue a b f c d
  exact IsLocalization.map_units (Localization.Away x) (⟨x, Submonoid.mem_powers x⟩ : Submonoid.powers x)

noncomputable def chartAwayMap : MvPolynomial {ij : I × J // ij ≠ (c,d)} K →ₐ[K] Localization.Away (overlapValue a b f c d) :=
  aeval fun ij => overlapValue a b (chartAwayEval f c d) ij.val.1 ij.val.2 * ↑((chartAwayUnit f c d).unit⁻¹)

theorem chartAwayMap_factor :
    ∃! g : MvPolynomial ({i : I // i ≠ c} ⊕ {j : J // j ≠ d}) K →ₐ[K]
        Localization.Away (overlapValue a b f c d),
      g.comp (chartMap K c d) = chartAwayMap f c d := by
  let u := chartAwayUnit f c d
  let w : I × J → Localization.Away (overlapValue a b f c d) :=
    fun ij => overlapValue a b (chartAwayEval f c d) ij.1 ij.2 * ↑(u.unit⁻¹)
  have hw : w (c,d) = 1 := u.unit.mul_inv
  exact chart_specialize_ring K c d w hw
    (fun i j => overlapValue_transition (chartAwayEval f c d) i c j d u)

end Q484.Height.SegreChart
