import Q484.SingleCrystal.ChainShiftJetRaw
namespace Q484.HeightFull
open NumberField IsDedekindDomain Q484.Division Q484.Local Q484.Mixed
open Q484.PositiveSection Q484.MovingCompare Q484.Smooth MvPolynomial Finset
open scoped Classical NumberField
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {T P K F U Y : Type} [Fintype T] [Fintype P] [Field K] [Field F] [Algebra K F] [NumberField F] {n : ℕ}
    [AddCommGroup Y] [Fintype Y] [DecidableEq Y]
theorem chainShiftJet [Fintype U] (denom : T → P) (point : Y → T → P → F)
    (W₀ : Fin n → T × P → MvPolynomial (T × P) K) (q₀ : U → MvPolynomial (T × P) K)
    (J d e : ℕ) (H G A B : ℝ) {c : ℕ} {R H₀ : ℝ} :
    let W := fun i j => MvPolynomial.map (algebraMap K F) (W₀ i j)
    let q := fun u => MvPolynomial.map (algebraMap K F) (q₀ u)
    let x := fun y (j : T × P) => point y j.1 j.2 / point y j.1 (denom j.1)
    ∀ (hd : ∀ u, (q u).totalDegree ≤ d) (he : ∀ i j, (W i j).totalDegree ≤ e)
    (hq : jointEnvelope (K := F) (fun z => ∃ u m, (q u).coeff m = z) H)
    (hw : jointEnvelope (K := F) (fun z => ∃ i j m, (W i j).coeff m = z) G)
    (hpA : ∀ (ψ : F →+* ℂ) u m, ‖ψ ((q u).coeff m)‖ ≤ Real.exp H)
    (hwA : ∀ (ψ : F →+* ℂ) i j m, ‖ψ ((W i j).coeff m)‖ ≤ Real.exp G)
    (hG : 0 ≤ G) (hA : 0 ≤ A)
    (geo : ChainShiftJetGeometry c R A B H₀ x),
    letI := geo.fj
    letI := geo.dj
    letI := geo.ga
    letI := geo.fa
    letI := geo.da
    letI := geo.fp
    letI := geo.np
    letI := geo.dp
    let M := zeroWordHeight (T × P) n J d e H G
    let D := d+J*e
    let L := Real.log (((D : ℝ)+1)^Fintype.card (T × P))
    let row := M + H₀*D + L
    let cap := (max 0 M + A*D + L) / Real.log 2
    let budget := (M + (B+A)*D + L) / Real.log 2
    ∀ m exponent bits : ℕ, 0 ≤ row →
    ballThreshold F + (⌈R^31⌉₊^2:ℕ)*row ≤ bits * Real.log 2 →
    cap ≤ m*R^(exponent+72) → (bits:ℝ) ≤ m*R^(exponent+72) → budget ≤ m*R^(exponent+72) →
    Nonempty (CurveShiftInput m exponent c R (fun u => productJet J (fun y : Multiplicative Y => jetAtPoint denom W₀ q₀ (point y.toAdd) u))) := by
  intro W q x hd he hq hw hpA hwA hG hA geo
  exact chainShiftJetRaw W q J d e H G A B hd he hq hw hpA hwA hG hA x geo
    (fun u y => jetAtPoint denom W₀ q₀ (point y) u)
    (fun u y k _ => jetAtPoint_eval denom W₀ q₀ (point y) u k)
#print axioms chainShiftJet
end Q484.HeightFull
