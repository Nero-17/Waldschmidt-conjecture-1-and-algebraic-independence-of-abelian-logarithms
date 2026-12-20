import Q484.HeightFull.RankArchTorusLaws
import Q484.HeightComplex.RankRayLong
namespace Q484.Height
open MarkedProjection MarkedUnit Q484.HeightDisk
open Q484.HeightComplex Q484.HeightGrid PowerSeries NormedSpace
set_option maxHeartbeats 1600000
variable {B A F T L G : Type} [AddCommGroup B] [AddCommGroup A]
  [NormedField F] [CharZero F] [AddCommGroup T] [NormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L] [AddCommGroup G]

theorem rankArchTorusLong (D : SigmaExtension A F) (φ : B →+ A) (b : B)
    (p : T →+ B) (κ : p.ker ≃+ Additive Fˣ) (S : B → T) (hs : ∀ c, p (S c) = c)
    (ψ : T →+ D.Point (φ b))
    (proj : ∀ y, (ψ y).base = φ (p y))
    (ker : ∀ a, ψ (κ.symm a).val = ⟨0,a⟩)
    (lift : G →+ T) (good : G → Prop) (R : G)
    (sec : ∀ g, good g ∨ g = R →
      ψ (S (p (lift g))) = D.zeroSection (φ b) (φ (p (lift g))))
    (f : F →+* ℂ) (σ : F →+* L) (H : Subtype good → PowerSeries F)
    (U X Y : PowerSeries F) (V : G → L) (s : F) (xq yq : L) (prime : ℕ) [Fact prime.Prime] [NormedAlgebra ℚ_[prime] L]
    (receive : ReceiveLaw f σ H U X Y (fun a => V a.val) (σ s) xq yq prime)
    (chord : ∀ a c (ha : good a) (hc : good c) (hac : good (a+c)),
      ∃ xr yr slope : F, ‖σ xr‖ ≤ (prime:ℝ)^2 ∧
      clearedChord f (H ⟨a,ha⟩) (H ⟨c,hc⟩) (H ⟨a+c,hac⟩) U X Y xr yr slope ∧
      σ ((D.μ (φ (p (lift a))) (φ (p (lift c))) (φ b)).toMul : F) =
        (-(σ slope + (σ yr-yq)/(2*(σ xr-xq))))⁻¹)
    (a : G) (ha : good a) (hra : good (R+a))
    {x y B₀ : ℕ → L} {g₂ z t q : L} (jet : HJet x y B₀ g₂)
    (hx : ‖x 0‖ ≤ (prime:ℝ)^3) (hy : ‖y 0‖ ≤ ((prime:ℝ)^3)^2)
    (hb : ‖B₀ 0‖ ≤ (prime:ℝ)^3) (hg : ‖g₂ / 2‖ ≤ ((prime:ℝ)^3)^3)
    (W Z : PowerSeries L) (a₁ b₂ : L)
    (hA : constantCoeff W = 1) (haW : ∀ n, ‖coeff n W‖ ≤ 1)
    (hT : UnitBound (prime:ℝ) Z) (ha₁ : coeff 1 W = -a₁)
    (ht₁ : coeff 1 Z = -a₁ / 2) (hb₂ : ‖b₂‖ ≤ 1)
    (hz : ‖z‖ ≤ ((prime:ℝ)^6)⁻¹) (ht : ‖t‖ ≤ ((prime:ℝ)^6)⁻¹) (hq : ‖q‖ ≤ ((prime:ℝ)^6)⁻¹)
    (nz : z ≠ 0) (nq : q ≠ 0)
    (v : L) :
    let M := longX W Z b₂
    let m := -(hValue (zetaSeries M) z/z+hValue (zetaSeries M) q/q+jetShiftB B₀ (z+q) 0 0-B₀ 0)
    let w := σ s * ((z+q)*hValue (sigmaSeries M) (z+q)) /
        (z*hValue (sigmaSeries M) z*(q*hValue (sigmaSeries M) q))*NormedSpace.exp (-t*q)
    ∀ (hs₀ : σ s ≠ 0) (scale : σ s = q*hValue (sSeries M) q)
    (mu : σ ((D.μ (φ (p (lift R))) (φ (p (lift a))) (φ b)).toMul : F) = (-m)⁻¹)
    (ray : rayLeft (PowerSeries.X * sigmaSeries M) (hExpSeries (hJetKernel x (B₀ 0))) z q =
      rayRight (PowerSeries.X * sigmaSeries M) (hExpSeries (hJetKernel x (B₀ 0))) z q)
    (va : V a = hValue (scalarSeries M * hExpSeries (hJetKernel x (B₀ 0))) q)
    (vra : V (R+a) = hValue (scalarSeries M * hExpSeries
      (hJetKernel (jetShift x z) (jetShiftB B₀ z t 0))) q)
    (base : σ (s * (markedCoordinate p κ S hs (lift R) : F)) / w = v),
    let ρ := fun u => s * (markedCoordinate p κ S hs (lift u) : F)
    (∀ u, good u → σ (ρ u) / V u ≠ 0) ∧
    (∀ u t, good u → good t → good (u+t) →
      σ (ρ (u+t)) / V (u+t) = σ (ρ u) / V u * (σ (ρ t) / V t)) ∧
    ∃ u, good u ∧ σ (ρ (R+u)) / V (R+u) = v * (σ (ρ u) / V u) := by
  intro M m w hs₀ scale mu ray va vra base
  have hm : m ≠ 0 := by
    intro he
    rw [he,neg_zero,inv_zero] at mu
    exact (D.μ (φ (p (lift R))) (φ (p (lift a))) (φ b)).toMul.ne_zero
      (σ.injective (mu.trans (map_zero σ).symm))
  refine rankArchTorusLaws D φ b p κ S hs ψ proj ker lift good R sec f σ H U X Y V s xq yq
    prime receive chord a ha hra m w v hs₀ hm mu ?_ base
  dsimp only [w]
  rw [va,vra,scale,mul_comm (_ / _ * NormedSpace.exp _) (hValue _ _)]
  exact rankRayLong prime jet hx hy hb hg W Z a₁ b₂ hA haW hT ha₁ ht₁ hb₂ hz ht hq nz nq hm ray
#print axioms rankArchTorusLong
end Q484.Height


