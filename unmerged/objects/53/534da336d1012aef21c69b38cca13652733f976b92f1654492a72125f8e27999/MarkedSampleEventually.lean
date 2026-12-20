import Q484.Main.SimultaneousGrid
import Q484.MixedFull.MarkedArchSample

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Filter Finset
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.Mixed
open Q484.Geometry Q484.Division Q484.Readout Q484.Local Q484.Main Q484.Scales
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000

noncomputable def markedSampleCount (n g r : ℕ) (δ : ℝ) :=
  2 * (⌊1 / δ⌋₊ + 1) * (1 + r + (n^2+n+1)) * 2 + 1 + (n+1)*g

private theorem markedRatePower (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      let q := ⌊(N : ℝ)^ε⌋₊
      1 < q ∧ N ≤ q^(2*(⌊1/ε⌋₊+1)) := by
  let d := ⌊1/ε⌋₊ + 1
  have hd : 1 / ε < (d:ℝ) := by simpa [d] using Nat.lt_floor_add_one (1/ε)
  have h : 1 < ε * (d:ℝ) := by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hd
  filter_upwards [eventually_ge_atTop 1, ((tendsto_rpow_atTop hε).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)] with N hN he
  intro q
  have hq : 2 ≤ q := Nat.le_floor (by push_cast; exact he)
  refine ⟨by omega,?_⟩
  have hup : (N:ℝ)^ε ≤ (q:ℝ)^2 := by
    have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
    have hfl : (N:ℝ)^ε < (q:ℝ) + 1 := Nat.lt_floor_add_one _
    nlinarith
  have hbound : (N:ℝ) ≤ (q:ℝ)^(2*d) := by
    calc
      _ = (N:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ (N:ℝ)^(ε*(d:ℝ)) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) h.le
      _ = ((N:ℝ)^ε)^d := Real.rpow_mul_natCast (by positivity) _ _
      _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hup d
  exact_mod_cast hbound

open NumberField.InfinitePlace Module in
theorem markedTestCount {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F]
    (place : Ideal (𝓞 K)) [place.IsMaximal] (n N r : ℕ) [NeZero N]
    (hN : 6 ≤ N) (hF : finrank ℚ F ≤ N^r) :
    3 * (((receivingPlaces F place).card + Fintype.card (InfinitePlace F)) *
      Fintype.card (FullGrid (Fin n) N)) ≤ N^(1 + r + (n^2+n+1)) := by
  classical
  have hp : place ≠ ⊥ := NeZero.ne _
  have hf : (receivingPlaces F place).card ≤ finrank K F := by
    rw [receivingPlaces_card, ← Ideal.sum_ramification_inertia (𝓞 F) K F hp]
    calc
      _ = ∑ _w ∈ primesOverFinset place (𝓞 F), (1 : ℕ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro w hw
        haveI : w.IsPrime := ((mem_primesOverFinset_iff hp (𝓞 F)).mp hw).1
        haveI : w.LiesOver place := ((mem_primesOverFinset_iff hp (𝓞 F)).mp hw).2
        haveI : w.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal w place
        rw [Ideal.ramificationIdx'_eq_ramificationIdx place w hp,
          Ideal.inertiaDeg'_eq_inertiaDeg place w]
        exact Nat.mul_pos (w.ramificationIdx_pos (𝓞 K)) (w.inertiaDeg_pos (𝓞 K))
  have hi : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
    have hd := card_add_two_mul_card_eq_rank F
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces]
    omega
  have hf' : (receivingPlaces F place).card ≤ finrank ℚ F := by
    rw [← finrank_mul_finrank ℚ K F]
    exact hf.trans (Nat.le_mul_of_pos_left _ finrank_pos)
  have hg : Fintype.card (FullGrid (Fin n) N) = N^(n^2+n+1) := by
    rw [Fintype.card_congr (fullGridEquiv (Fin n) N)]
    simp only [Fintype.card_fun, Fintype.card_fin, Letter, Fintype.card_sum,
      Fintype.card_unit, Fintype.card_prod]
    congr 1
    ring
  have hcount : 3 * ((receivingPlaces F place).card + Fintype.card (InfinitePlace F)) ≤
      N * N^r := by
    calc
      _ ≤ 6 * finrank ℚ F := by omega

      _ ≤ _ := Nat.mul_le_mul hN hF
  rw [← mul_assoc, hg, pow_add N (1 + r), pow_add N 1, pow_one]
  exact Nat.mul_le_mul_right _ hcount

theorem markedSampleEventually {K : Type} [Field K] [NumberField K]
    (place : Ideal (𝓞 K)) [place.IsMaximal]
    {n k : ℕ} (hn : 0 < n) (hk : 0 < k) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (g r Cinc height : ℕ) :
    ∀ᶠ m : ℕ in atTop,
      let N := m^k
      let q := ⌊(N:ℝ)^δ⌋₊
      let s := ⌈smoothR m^31⌉₊^2
      let c := markedSampleCount n g r δ
      ∀ [NeZero N] {F : Type} [Field F] [NumberField F] [Algebra K F],
        Module.finrank ℚ F ≤ N^r →
        0 < q ∧ 2*c ≤ s ∧ Fintype.card (Option (Fin n))*g ≤ 2*c ∧
        3 * (s.choose (g+1) * (Fintype.card (Option (Fin n))*Cinc)) < N^2 ∧
        3 * (s*s) < Fintype.card (Option (Fin n) → Fin n → ZMod N) ∧
        3 * ((((receivingPlaces F place).card + Fintype.card (InfinitePlace F)) *
          Fintype.card (FullGrid (Fin n) N)) * s.choose c) < q^c ∧
        (N:ℝ)^height ≤ Real.exp (smoothR m ^ 2) := by
  let c₀ := markedSampleCount n g r δ
  obtain ⟨m₀,h₀⟩ := eventually_atTop.1 (markedRatePower δ hδ)
  filter_upwards [simultaneous_budget hk hδ hδ' c₀ ((n+1)*Cinc) g,
    eventually_ge_atTop m₀, eventually_ge_atTop 6,
    markedSampleDouble_capacity c₀, markedArchScale k height] with m hbudget hm hK hcap hheight
  intro N q s c _ F _ _ _ hF
  have hN : m₀ ≤ N := hm.trans (Nat.le_self_pow hk.ne' m)
  obtain ⟨hq,hpow⟩ := h₀ N hN
  obtain ⟨_,hL,hi,hp,_⟩ := hbudget
  refine ⟨Nat.zero_lt_of_lt hq,hcap,?_,?_,hp.trans_le ?_,?_,hheight⟩
  · rw [Fintype.card_option,Fintype.card_fin]
    unfold c markedSampleCount
    omega
  · rw [Fintype.card_option,Fintype.card_fin,← Nat.mul_assoc]
    exact hi
  · rw [Fintype.card_fun,Fintype.card_fun,ZMod.card,Fintype.card_option,Fintype.card_fin]
    exact (Nat.le_self_pow hn.ne' N).trans (Nat.le_self_pow (by omega : n+1 ≠ 0) _)
  · exact simultaneous_test_budget hq hpow
      (markedTestCount place n N r (hK.trans (Nat.le_self_pow hk.ne' m)) hF) hL
      (by unfold c markedSampleCount; omega)

end Q484.Mixed

