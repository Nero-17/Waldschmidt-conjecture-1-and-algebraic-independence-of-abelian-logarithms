import Q484.SignedFull.KatoHTraceStrong23
import Q484.SignedFull.KatoHAction22

namespace Q484.Signed

theorem katoHProjection23 {G Δ M : Type*} [Group G] [Group Δ] [Fintype Δ]
    [AddCommGroup M] [DistribMulAction G M] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace Δ] [DiscreteTopology Δ] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousSMul G M]
    (π : G →* Δ) (s : Δ → G) (hs : ∀ x, π (s x) = x) (hπ : Continuous π) :
    ∃ (r : katoHOne22 G M →+ katoHOne22 π.ker M)
      (c : katoHOne22 π.ker M →+ katoHOne22 G M)
      (a : Δ → katoHOne22 π.ker M →+ katoHOne22 π.ker M),
      (∀ (a : katoHOne22 G M) (f : G → M), a.val = QuotientAddGroup.mk f →
        (r a).val = QuotientAddGroup.mk (fun n : π.ker => f n)) ∧
      (∀ (a : katoHOne22 π.ker M) (f : π.ker → M), a.val = QuotientAddGroup.mk f →
        (c a).val = QuotientAddGroup.mk (katoTransfer22 π s hs f)) ∧
      (∀ x (b : katoHOne22 π.ker M) (f : π.ker → M), b.val = QuotientAddGroup.mk f →
        (a x b).val = QuotientAddGroup.mk (katoConjCochain22 π (s x) f)) ∧
      (∀ x b, a x (r (c b)) = r (c b)) ∧
      ∀ {p : ℕ} [Fact p.Prime] {H U : Type*} [AddCommGroup H] [AddCommGroup U]
        [Module ℚ_[p] H] [Module ℚ_[p] U]
        (down : katoHOne22 G M →+ H) (up : katoHOne22 π.ker M →+ U)
        (dH : ∀ y, ∃ n : ℕ, ∃ b, (p : ℚ_[p]) ^ n • y = down b)
        (dU : ∀ y, ∃ n : ℕ, ∃ b, (p : ℚ_[p]) ^ n • y = up b)
        (act : Δ →* (U ≃ₗ[ℚ_[p]] U)) (res : H →ₗ[ℚ_[p]] U) (cor : U →ₗ[ℚ_[p]] H)
        (hr : ∀ b, res (down b) = up (r b)) (hc : ∀ b, cor (up b) = down (c b))
        (ha : ∀ x b, act x (up b) = up (a x b)),
        (∀ y, res (cor y) = ∑ x : Δ, act x y) ∧
        (∀ y, cor (res y) = (Fintype.card Δ : ℚ_[p]) • y) := by
  obtain ⟨r,c,a,rr,cc,rep,tr,deg⟩ := katoHTraceStrong23 (M := M) π s hs hπ
  have mul := (katoHAction22 π s hs a rep).2
  refine ⟨r,c,a,rr,cc,rep,?_,?_⟩
  · intro x b
    rw [tr, map_sum]
    simp only [← mul]
    exact Fintype.sum_equiv (Equiv.mulLeft x) _ _ (fun _ => rfl)
  intro p _ H U _ _ _ _ down up dH dU act res cor hr hc ha
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  constructor
  · intro y
    obtain ⟨n,b,hb⟩ := dU y
    apply (show Function.Injective (fun y : U => (p : ℚ_[p]) ^ n • y) from by
      intro a b e
      simpa only [inv_smul_smul₀ (pow_ne_zero n hp)] using
        congrArg (fun y : U => ((p : ℚ_[p]) ^ n)⁻¹ • y) e)
    dsimp only
    rw [← map_smul, ← map_smul, hb, hc, hr, tr, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl (fun x _ => by rw [← map_smul, hb, ha])
  · intro y
    obtain ⟨n,b,hb⟩ := dH y
    apply (show Function.Injective (fun y : H => (p : ℚ_[p]) ^ n • y) from by
      intro a b e
      simpa only [inv_smul_smul₀ (pow_ne_zero n hp)] using
        congrArg (fun y : H => ((p : ℚ_[p]) ^ n)⁻¹ • y) e)
    dsimp only
    rw [← map_smul, ← map_smul, hb, hr, hc, deg, map_nsmul,
      smul_comm ((p : ℚ_[p]) ^ n), hb, Nat.cast_smul_eq_nsmul]

#print axioms katoHProjection23
end Q484.Signed


