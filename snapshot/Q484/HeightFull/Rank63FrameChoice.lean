import Q484.HeightComplex.RankFrameSmall
import Q484.HeightComplex.RankMultipleFree
import Q484.HeightComplex.RankAvoidXY
namespace Q484.Height
open Q484.HeightFull Filter Topology
open scoped Classical
local instance rankChoicePrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem rank63FrameChoice {I : Type} [Fintype I]
    (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    [TopologicalSpace (bernardiFibre W p)] [IsTopologicalAddGroup (bernardiFibre W p)]
    [CompactSpace (bernardiFibre W p)] [T2Space (bernardiFibre W p)]
    [TotallyDisconnectedSpace (bernardiFibre W p)]
    (q : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p.val])
    (P : I → (W.map (Int.castRingHom ℚ)).Point) (free : LinearIndependent ℤ P)
    (globalLog : ∃ L : bernardiFibre W p →+ ℚ_[p.val], Continuous L ∧
      q = L.comp (bernardiActualPoint W p.val))
    {U : Set (bernardiFibre W p)} {V : Set ℚ_[p.val]}
    (hU : U ∈ 𝓝 0) (hV : V ∈ 𝓝 0)
    {F : Type} [Field F] [CharZero F] {g₂ g₃ : F}
    (f : (W.map (Int.castRingHom ℚ)).Point →+ (markedShort g₂ g₃).Point)
    (inj : Function.Injective f) (k : ℕ) (hk : 0 < k) :
    ∃ m : ℕ, 2 ≤ m ∧ k ∣ m ∧ ∀ n : ℕ, 0 < n → m ∣ n →
      (∀ x ∈ AddSubgroup.closure (Set.range P),
        bernardiActualPoint W p.val (n • x) ∈ U ∧ q (n • x) ∈ V) ∧
      LinearIndependent ℤ (fun i => f (n • P i)) ∧
      ∀ i, markedX (f (n • P i)) ≠ 0 ∧ markedY (f (n • P i)) ≠ 0 := by
  obtain ⟨b,hb,hkb,small⟩ := rankFrameSmallClosure W p q P k hk globalLog hU hV
  have ind : LinearIndependent ℤ (fun i => f (P i)) := by
    simpa only [one_smul] using rankMultipleImageFree free 1 Nat.one_pos f inj
  obtain ⟨a,ha⟩ := eventually_atTop.1 (rankAvoidXY _ ind)
  refine ⟨b * (a+1), by nlinarith, dvd_trans hkb (dvd_mul_right _ _),?_⟩
  intro n hn hd
  refine ⟨small n (dvd_trans (dvd_mul_right _ _) hd),rankMultipleImageFree free n hn f inj,?_⟩
  have hle := Nat.le_of_dvd hn hd
  simpa only [map_nsmul] using ha n (by nlinarith)
#print axioms rank63FrameChoice
end Q484.Height
