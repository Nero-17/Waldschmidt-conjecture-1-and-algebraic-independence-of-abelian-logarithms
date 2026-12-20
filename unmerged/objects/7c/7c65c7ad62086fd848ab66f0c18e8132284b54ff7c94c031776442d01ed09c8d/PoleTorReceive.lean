import Q484.HeightComplex.PoleTorGauss
import Q484.HeightFull.HValueCommonLaw
namespace Q484.Height
open MarkedProjection MarkedUnit Q484.HeightDisk
set_option maxHeartbeats 1400000
variable {B A F T L I : Type} [AddCommGroup B] [AddCommGroup A] [NormedField F]
  [AddCommGroup T] [NormedField L]

theorem hpTorReceiveMul (D : SigmaExtension A F) (φ : B →+ A) (b : B)
    (p : T →+ B) (κ : p.ker ≃+ Additive Fˣ) (S : B → T) (hs : ∀ c, p (S c) = c)
    (ψ : T →+ D.Point (φ b))
    (proj : ∀ y, (ψ y).base = φ (p y))
    (ker : ∀ a, ψ (κ.symm a).val = ⟨0,a⟩)
    (i j : T) (good : T → Prop)
    (sec : ∀ y, good y → ψ (S (p y)) = D.zeroSection (φ b) (φ (p y)))
    (hi : good i) (hj : good j) (hk : good (i+j))
    {f : F →+* ℂ} {σ : F →+* L} {H : I → PowerSeries F}
    {U X Y : PowerSeries F} {V : I → L} {s xq yq : L} {prime : ℕ}
    (law : ReceiveLaw f σ H U X Y V s xq yq prime)
    (r t u : I) (xr yr slope : F) (hx : ‖σ xr‖ ≤ (prime:ℝ)^2)
    (chord : clearedChord f (H r) (H t) (H u) U X Y xr yr slope)
    (mu : σ ((D.μ (φ (p i)) (φ (p j)) (φ b)).toMul : F) =
      (-(σ slope + (σ yr-yq)/(2*(σ xr-xq))))⁻¹) :
    s * σ (markedCoordinate p κ S hs (i+j) : F) / V u =
      s * σ (markedCoordinate p κ S hs i : F) / V r *
      (s * σ (markedCoordinate p κ S hs j : F) / V t) := by
  have e := (law.2.1 r t u xr yr slope hx chord).2
  have nz (a : I) : V a ≠ 0 := norm_ne_zero_iff.mp (by rw [law.1 a]; exact one_ne_zero)
  have h := mul_ne_zero (nz r) (nz t)
  rw [e] at h
  have den := left_ne_zero_of_mul h
  exact hpTorGaussMul D φ b p κ S hs ψ proj ker i j good sec hi hj hk σ s _
    (V r) (V t) (V u) (neg_ne_zero.mp (left_ne_zero_of_mul den)) (right_ne_zero_of_mul den)
    mu ((eq_div_iff den).mpr ((mul_comm _ _).trans e.symm))

#print axioms hpTorReceiveMul
end Q484.Height
