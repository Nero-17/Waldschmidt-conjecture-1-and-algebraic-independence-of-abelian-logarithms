import Q484.HeightFull.GoodOpenBase
import Q484.JointCrystal.ManyRealCostZero
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.Division IntermediateField
open IsLocalRing NumberField
set_option maxHeartbeats 1600000
variable {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]

theorem many_real_cost_integral (x : K) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧
      ∀ l : ℕ, l.Prime → l ∉ S → ∀ (H : IntermediateField K L) (O : Type)
        [CommRing O] [IsLocalRing O] [CharP (ResidueField O) l] [Algebra O H]
        (base : 𝓞 K →+* O), (∀ z : 𝓞 K, algebraMap O H (base z) = algebraMap K H (z : K)) →
        ∃ t : O, algebraMap O H t = algebraMap K H x := by
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (𝓞 K) x
  obtain ⟨S,hS,hs⟩ := good_open_units b (nonZeroDivisors.ne_zero hb)
  refine ⟨S,hS,?_⟩
  intro l hl h H O _ _ _ _ base compat
  obtain ⟨u,hu⟩ := hs l hl h base
  refine ⟨base a * ↑(u⁻¹),?_⟩
  rw [map_mul,compat,map_div₀]
  change algebraMap K H (a : K) * _ = _ / algebraMap K H (b : K)
  rw [← compat b,← hu]
  exact (eq_div_iff ((u.isUnit.map (algebraMap O H)).ne_zero)).mpr
    (by rw [mul_assoc,← map_mul,Units.inv_mul,map_one,mul_one])

end Q484.JointCrystal
