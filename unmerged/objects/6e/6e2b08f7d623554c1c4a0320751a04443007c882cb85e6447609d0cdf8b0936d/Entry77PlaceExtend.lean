import Q484.Katz.Entry77DenseLift

namespace Q484.Katz
open Q484.Division NumberField IsDedekindDomain

variable {Base K : Type} [Field Base] [NumberField Base] [NormedField K]
    [IsAlgClosed K] [CompleteSpace K]
    (F : Type) [Field F] [NumberField F] [Algebra Base F]
    (p : ℕ) [hp : Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]

theorem entry77PlaceExtend (σ : Base →+* K)
    (hπ : ‖(p : K)‖ = (p : ℝ)⁻¹)
    (ball : ∀ x, ‖σ x‖ ≤ 1 ↔
      (⟨place, inferInstance, NeZero.ne place⟩ : HeightOneSpectrum (𝓞 Base)).valuation Base x ≤ 1) :
    ∃ lift : ∀ v, receiveField F p place v →+* K,
      (∀ v a, ‖lift v a‖ = ‖a‖) ∧
      ∀ v a, lift v (algebraMap F _ (algebraMap Base F a)) = σ a := by
  haveI : FiniteDimensional Base F := Module.Finite.of_restrictScalars_finite ℚ Base F
  have hn : ∀ w x, ‖σ x‖ = receiveAbs Base p place w x := by
    intro w x
    rw [← norm_valuedCompletion]
    exact (entry77BaseNorm Base p place σ hπ ball w x).symm
  obtain ⟨s, ns, cs⟩ := entry77PlaceLift Base p place (fun _ => σ) hn
  obtain ⟨a, ha⟩ := placesAbove_nonempty (F := Base) (NeZero.ne place)
  let w : ↥(primesOverFinset place (𝓞 Base)) := ⟨a, ha⟩
  let M := receiveField Base p place w
  letI : NontriviallyNormedField M := NontriviallyNormedField.ofNormNeOne (by
    have h : ‖(p : M)‖ = (p : ℝ)⁻¹ := receive_norm_cast Base p place w
    have lt : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
    exact ⟨(p : M), norm_pos_iff.mp (h.symm ▸ inv_pos.mpr (zero_lt_one.trans lt)),
      h.trans_lt (inv_lt_one_of_one_lt₀ lt) |>.ne⟩)
  letI : IsUltrametricDist M := receive_ultrametric Base p place w
  suffices H : ∀ v, ∃ f : receiveField F p place v →+* K,
      (∀ x, ‖f x‖ = ‖x‖) ∧ ∀ x, f (algebraMap F _ (algebraMap Base F x)) = σ x by
    choose f n c using H
    exact ⟨f, n, c⟩
  intro v
  let τ := (algebraMap F (receiveField F p place v)).comp (algebraMap Base F)
  obtain ⟨r, nr, cr⟩ := entry77PlaceLift Base p place (fun _ => τ)
    (fun t x => (entry77BaseNorm F p place σ hπ ball v x).trans (hn t x))
  obtain ⟨f, nf, cf⟩ := entry77DenseLift (algebraMap Base M)
    (algebraMap F (receiveField F p place v)) (receive_dense F p place v)
    (r w) (s w) (nr w) (ns w) (cr w)
  refine ⟨f, nf, fun x => ?_⟩
  change f (τ x) = σ x
  rw [← cr w x, cf]
  exact cs w x

#print axioms entry77PlaceExtend
end Q484.Katz
