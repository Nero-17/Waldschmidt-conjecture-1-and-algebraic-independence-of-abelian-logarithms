import Q484.MixedSlots.ThreeGridZeroBadIntegralN7
import Q484.Smooth.Ideal

namespace Q484.Crystal.NeroFirstCopy
open Q484.Local Q484.Smooth MvPolynomial
open scoped NumberField Classical

theorem threeGridZeroBadEntryN7 {K : Type} [Field K] [NumberField K]
    (den : ℕ) (x : K) (clear : IdealClears (Ideal.span {(den : 𝓞 K)}) x) :
    IsIntegral ℤ (algebraMap (𝓞 K) K (den : 𝓞 K) * x) := by
  obtain ⟨b,hb⟩ := clear (den : 𝓞 K) (Ideal.subset_span (Set.mem_singleton _))
  rw [hb]
  exact b.property

theorem threeGridZeroBadClearN7 {K V I Ω S : Type} [Field K] [NumberField K]
    {E : S → Type} [∀ v, NormedField (E v)] [∀ v, IsUltrametricDist (E v)]
    (embed : ∀ v, K →+* E v) (point : ∀ v, V → E v) (perm : S → Equiv.Perm I)
    (raw : Ω → Matrix I I (MvPolynomial V K)) (den : ℕ) (hpos : 0 < den)
    {R H : ℝ} {D : ℕ} (hx : ∀ v a, ‖point v a‖ ≤ R)
    (clear : ∀ u i j m, IdealClears (Ideal.span {(den : 𝓞 K)}) ((raw u i j).coeff m))
    (hd : ∀ u i j, (raw u i j).totalDegree ≤ D)
    (price : ∀ v, (max 1 R)^D ≤ (2 : ℝ)^H * ‖(den : E v)‖) :
    ∀ v u i j, ‖(((waveShear (perm v) (raw u)).map (MvPolynomial.map (embed v))).map
      (eval (point v))) i j‖ ≤ (2 : ℝ)^H := by
  refine threeGridZeroBadIntegralN7 embed point perm raw (fun _ => (den : 𝓞 K))
    hx (fun _ u i j m => threeGridZeroBadEntryN7 den _ (clear u i j m)) hd ?_
  intro v
  simpa only [map_natCast] using price v

#print axioms threeGridZeroBadEntryN7
#print axioms threeGridZeroBadClearN7
end Q484.Crystal.NeroFirstCopy
