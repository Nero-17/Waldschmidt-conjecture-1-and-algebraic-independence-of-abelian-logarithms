import Q484.HeightFull.MarkedOrbitLocalMatched
import Q484.HeightFull.MarkedOrbitHeightPolar
namespace Q484.HeightFull
open Q484.Height Q484.HeightDisk Q484.HeightGrid PowerSeries Q484.Signed Filter Topology
open scoped Classical
open Q484.Mixed Q484.Crystal
local instance torusLocalPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable (B : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
local notation "E" => WeierstrassCurve.map B (Int.castRingHom ℚ_[p.val])
local notation "M" => WeierstrassCurve.map B (Int.castRingHom ℚ)
set_option maxHeartbeats 2600000
theorem markedOrbitLocalTorus (hB : B.Δ ≠ 0)
    [top : ∀ w, TopologicalSpace (bernardiFibre B w)]
    [IsTopologicalAddGroup (bernardiFibre B p)] [CompactSpace (bernardiFibre B p)]
    [T2Space (bernardiFibre B p)] [TotallyDisconnectedSpace (bernardiFibre B p)]
    (topology : ∀ w, top w = rankProjectiveTopology B w)
    {R₀ : PowerSeries ℚ} (chart : SigmaFormalChart (bernardiCurve B) R₀)
    (q : (M).toAffine.Point →+ ℚ_[p.val])
    (eq : ∀ᶠ A in comap (bernardiActualPoint B p.val) (𝓝 0),
      q A = bernardiActualLog B p.val chart (bernardiActualPoint B p.val A))
    (l : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val])
    (hl : NormalizedLog p.val (RingHom.id ℚ_[p.val]) l)
    (h : (M).toAffine.Point → ℚ_[p.val])
    (hh : BernardiNormalized (bernardiHeight (bernardiLogValue l) bernardiX
      (fun A => bernardiSum (PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R₀) (q A))) h)
    {I : Type} [Fintype I] [LinearOrder I] (R : I → (M).toAffine.Point)
    (free : LinearIndependent ℤ R) :
    ∃ k : ℕ, 0 < k ∧ ∀ n : ℕ, 0 < n → k ∣ n →
    let P := fun i => n • R i
    let s := markedOrbitS M
    let d := fun x : (M).toAffine.Point => (Nat.sqrt (bernardiX x).den : ℚ)
    let r := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R₀
    let σ := bernardiSum (r + C ((B.b₂ : ℚ_[p.val])/12))
    let t := fun x => cmZeta ((bernardiCurve B).map (algebraMap ℚ ℚ_[p.val])) r (q x) - 1 / (s x : ℚ_[p.val])
    ∃ S D : PairIndex I → ℚˣ,
      (∀ j, (S j : ℚ) = orbitSmallS P s j) ∧
      (∀ j, (D j : ℚ) = orbitDRatio P d j) ∧
      (∀ j, orbitΘ P q σ j ≠ 0) ∧
      (∀ j, ‖orbitTq P q t j‖ ≤ twistRadius p.val) ∧
      (∀ j, ‖((D j : ℚ) : ℚ_[p.val]) / orbitΘ P q σ j‖ = 1) ∧
      ∀ j, bernardiLogValue l (((D j : ℚ) : ℚ_[p.val]) / orbitΘ P q σ j) + orbitTq P q t j =
        (n : ℚ_[p.val])^2 * heightPolar h (R j.val.1) (R j.val.2) +
          ((B.b₂ : ℚ_[p.val])/12) * q (P j.val.1) * q (P j.val.2) + t (P j.val.1) * q (P j.val.2) := by
  obtain ⟨a,ha,run⟩ := markedOrbitLocalMatched B p hB topology chart q eq R free
  obtain ⟨b,hb,polar⟩ := markedOrbitHeightPolar B p topology chart q eq l hl h hh R free
  refine ⟨a*b,Nat.mul_pos ha hb,?_⟩
  intro n hn hd P s d r σ t
  obtain ⟨S,D,hS,hD,_,hΘ,small,normUnit,_⟩ := run n hn (dvd_trans (dvd_mul_right a b) hd)
  refine ⟨S,D,hS,hD,hΘ,small,normUnit,?_⟩
  intro j
  rw [polar n hn (dvd_trans (dvd_mul_left b a) hd) j,sub_add_cancel,hD j]
  simp only [orbitDRatio,orbitΘ,orbitTq,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,map_add,P,d,σ,r]
#print axioms markedOrbitLocalTorus
end Q484.HeightFull
