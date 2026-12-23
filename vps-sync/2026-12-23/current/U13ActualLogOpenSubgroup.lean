import U13ActualLogInverse
import U13ProjectiveTContinuous
import U13LocalBallSubgroup
import Q484.Unnumbered20.ShortZero

namespace Q484.Height
open Filter Topology Q484.Signed
open scoped Classical
local instance u13OpenPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192

/-- On the projective fibre only the sum at the origin is needed. -/
theorem u13_actual_log_open_subgroup (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (hW : W.Δ ≠ 0) {R : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) R) :
    letI := rankProjectiveTopology W p
    let l := bernardiActualLog W p.val d
    ∀ V ∈ 𝓝 (0 : bernardiFibre W p), ∃ H : AddSubgroup (bernardiFibre W p),
      (H : Set (bernardiFibre W p)) ⊆ V ∧ IsOpen (H : Set (bernardiFibre W p)) ∧
      (H : Set (bernardiFibre W p)).Infinite ∧
      ∃ (e : ℚ_[p.val] → bernardiFibre W p) (r : ℝ), 0 < r ∧
        (H : Set (bernardiFibre W p)) = e '' Metric.ball 0 r ∧
        l '' (H : Set (bernardiFibre W p)) = Metric.ball 0 r ∧
        (∀ x ∈ H, ∀ y ∈ H, l (x+y) = l x + l y) ∧
        (∀ x ∈ H, e (l x) = x) ∧ (∀ z ∈ Metric.ball 0 r, l (e z) = z) := by
  intro l V hV
  letI top : TopologicalSpace (bernardiFibre W p) := rankProjectiveTopology W p
  let T := fun P : bernardiFibre W p =>
    bernardiProjectiveT W p.val (bernardiActualX W p.val P) (bernardiActualY W p.val P)
  obtain ⟨e,he,hl,_,te,tl,back,right⟩ := u13_actual_log_inverse W p hW d
  obtain ⟨O,op,hO,ct⟩ := u13_projective_t_continuous W p hW
  obtain ⟨sum,law⟩ := rankShortZeroLaw W p hW d
  have coord : ∀ᶠ P in 𝓝 (0 : bernardiFibre W p), ContinuousAt T P := by
    filter_upwards [op.mem_nhds hO] with P hp
    exact ct P hp
  have small := u13_local_ball_subgroup (G := bernardiFibre W p) p.val l e hl he tl te
    (back.mono fun _ h => h.1) right law sum T (back.mono fun _ h => h.2) coord
  obtain ⟨H,sub,opened,inf,ball⟩ := small V hV
  exact ⟨H,sub,opened,inf,e,ball⟩

#print axioms u13_actual_log_open_subgroup
end Q484.Height
