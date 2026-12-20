import Q484.JointCrystal.ManyNodeSampleParameters
import Q484.SingleCrystal.ChainSource
namespace Q484.JointCrystal
open NumberField Filter Q484.Scales
set_option maxHeartbeats 2000000

theorem manyNodeSampleFields {m D : ℕ → ℕ} (scale : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {ε : ℝ} (he : 0 < ε)
    (I : Type) [Fintype I] [DecidableEq I] (A d pole recvCount awayCount : ℕ) :
    let T := Fintype.card (CurveBoxBlock I)
    ∃ c : ℕ, T ≤ c ∧ awayCount ≤ c ∧ ∀ᶠ i in atTop,
    let N := m i ^ k
    let R := smoothR (m i)
    let P := ⌈R^31⌉₊^2
    ∃ q : ℕ, 0 < q ∧ (c:ℝ) ≤ R ∧ c ≤ P ∧ 3*(P.choose 2*T) < N^2 ∧
      (∀ [NeZero N], 3*(P*P) < Fintype.card (CurveBoxBlock I → Fin 2 → ZMod N)) ∧
      (∀ [NeZero N] {F : Type} [Field F] [NumberField F] (recv : Finset (FinitePlace F)),
        recv.card + Fintype.card (InfinitePlace F) ≤ N^A →
        3*(((recv.card + Fintype.card (InfinitePlace F))*Fintype.card (Fin d → ZMod N))*P.choose c) < q^c) ∧
      T*pole*q ≤ N^2 ∧ T*recvCount*q ≤ N^2 ∧
      2*q*Fintype.card I ≤ ⌊(N:ℝ)^ε⌋₊ ∧ 2*q ≤ ⌊(N:ℝ)^ε⌋₊ := by
  intro T
  obtain ⟨c,hc,ha,ev⟩ := manyNodeSampleParameters scale hk he I A d pole recvCount awayCount
  refine ⟨c,hc,ha,?_⟩
  filter_upwards [ev] with i h
  intro N R P
  obtain ⟨q,hq,hr,cp,hi,hp,ht,rest⟩ := h
  refine ⟨q,hq,hr,cp,hi,?_,?_,rest⟩
  · intro _
    have hpos : 1 ≤ Fintype.card (CurveBoxBlock I) := Fintype.card_pos_iff.mpr ⟨.inr (.inl 0)⟩
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    exact hp.trans_le (by simpa using Nat.pow_le_pow_right (show 0 < N^2 from pow_pos (NeZero.pos N) 2) hpos)
  · intro _ F _ _ recv hrecv
    simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using ht _ hrecv
#print axioms manyNodeSampleFields
end Q484.JointCrystal
