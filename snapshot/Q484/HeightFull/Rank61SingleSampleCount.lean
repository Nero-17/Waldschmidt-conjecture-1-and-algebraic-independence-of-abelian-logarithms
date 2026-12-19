import Q484.JointCrystal.ManyNodeSampleParameters
import Q484.SingleCrystal.ChainTowerPlaces

namespace Q484.JointCrystal
open NumberField Q484.Local Q484.Scales Filter Module
open scoped NumberField Classical

theorem rank61SingleSampleCount {m D : ℕ → ℕ} (scale : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {ε : ℝ} (he : 0 < ε)
    (I : Type) [Fintype I] (bound d pole recvCount awayCount : ℕ)
    {K : Type} [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})] :
    let T := Fintype.card (CurveBoxBlock I)
    ∃ c : ℕ, 1 ≤ c ∧ T ≤ c ∧ awayCount ≤ c ∧ ∀ᶠ i in atTop,
    let N := m i ^ k
    let R := smoothR (m i)
    let P := ⌈R^31⌉₊^2
    ∃ q : ℕ, 0 < q ∧ (c:ℝ) ≤ R ∧ c ≤ P ∧ 3*(P*P) < N^2 ∧
      T*pole*q ≤ N^2 ∧ T*recvCount*q ≤ N^2 ∧
      2*q*Fintype.card I ≤ ⌊(N:ℝ)^ε⌋₊ ∧ 2*q ≤ ⌊(N:ℝ)^ε⌋₊ ∧
      ∀ [NeZero N] {F : Type} [Field F] [NumberField F] [Algebra K F] [FiniteDimensional K F],
        finrank K F ≤ N^bound →
        3*((((receivingPlaces F place).card + Fintype.card (InfinitePlace F)) *
          Fintype.card (Fin d → ZMod N))*P.choose c) < q^c := by
  intro T
  obtain ⟨c,hc,ha,counts⟩ := manyNodeSampleParameters scale hk he I (bound+1) d pole recvCount awayCount
  have hT : 1 ≤ Fintype.card (CurveBoxBlock I) := Fintype.card_pos_iff.mpr ⟨.inr (.inl 0)⟩
  refine ⟨c,hT.trans hc,hc,ha,?_⟩
  filter_upwards [counts, scale.m_top.eventually (eventually_ge_atTop (2 * finrank ℚ K))]
    with i hi hm
  intro N R P
  obtain ⟨q,hq,hr,cp,_,hp,ht,hpole,hrecv,hi₁,hi₂⟩ := hi
  refine ⟨q,hq,hr,cp,hp,hpole,hrecv,hi₁,hi₂,?_⟩
  intro _ F _ _ _ _ hd
  have hn : 2 * finrank ℚ K ≤ N := hm.trans (Nat.le_self_pow hk.ne' (m i))
  have hplaces := curveTowerPlaces p place hn hd
  simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using ht _ hplaces

#print axioms rank61SingleSampleCount
end Q484.JointCrystal
