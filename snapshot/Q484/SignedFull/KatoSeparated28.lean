import Q484.SignedFull.KatoCyclo23

namespace Q484.Signed

set_option maxHeartbeats 1000000

theorem katoHOneSeparated28 (p : ℕ) (G : Type*) {M : Type*}
    [Group G] [TopologicalSpace G] [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [CompactSpace M] [T2Space M]
    [DistribMulAction G M] [ContinuousSMul G M]
    (sep : ∀ x : M, (∀ n : ℕ, ∃ y : M, (p ^ n : ℕ) • y = x) → x = 0)
    (x : katoHOne22 G M)
    (hx : ∀ n : ℕ, ∃ y : katoHOne22 G M, (p ^ n : ℕ) • y = x) : x = 0 := by
  let q := QuotientAddGroup.mk' (signedCoboundary G M).range
  obtain ⟨f,_,hf⟩ := x.property
  change q f = x.val at hf
  let S := fun n : ℕ => {m : M | f - signedCoboundary G M m ∈
    Set.range (fun b : G → M => (p ^ n : ℕ) • b)}
  have closed (n : ℕ) : IsClosed (S n) := by
    have hc : Continuous (signedCoboundary G M) := by
      apply continuous_pi
      intro g
      change Continuous (fun m : M => g • m - m)
      exact (continuous_const.smul continuous_id).sub continuous_id
    have hr : Continuous (fun b : G → M => (p ^ n : ℕ) • b) :=
      (continuous_id : Continuous (fun b : G → M => b)).const_smul (p ^ n : ℕ)
    exact (isCompact_range hr).isClosed.preimage (continuous_const.sub hc)
  have dec (n : ℕ) : S (n+1) ⊆ S n := by
    rintro m ⟨b,hb⟩
    refine ⟨p • b, ?_⟩
    change (p ^ n : ℕ) • (p • b) = _
    rw [← mul_smul, ← pow_succ]
    exact hb
  have ne (n : ℕ) : (S n).Nonempty := by
    obtain ⟨y,hy⟩ := hx n
    obtain ⟨b,_,hb⟩ := y.property
    change q b = y.val at hb
    have he : q (f - (p ^ n : ℕ) • b) = 0 := by
      rw [map_sub, map_nsmul, hf, hb, ← hy]
      exact sub_self _
    obtain ⟨m,hm⟩ := (QuotientAddGroup.eq_zero_iff _).mp he
    exact ⟨m,b,by rw [hm,sub_sub_cancel]⟩
  obtain ⟨m,hm⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S dec ne (closed 0).isCompact closed
  have he : f - signedCoboundary G M m = 0 := by
    funext g
    apply sep
    intro n
    obtain ⟨b,hb⟩ := Set.mem_iInter.mp hm n
    exact ⟨b g,congrFun hb g⟩
  apply Subtype.ext
  rw [← hf]
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨m,(sub_eq_zero.mp he).symm⟩

theorem katoCompatibleSeparated28 (p : ℕ) {A : ℕ → Type*}
    [∀ i, AddCommGroup (A i)] (d : ∀ i, A (i+1) →+ A i)
    (sep : ∀ i (x : A i), (∀ n : ℕ, ∃ y : A i, (p ^ n : ℕ) • y = x) → x = 0)
    (x : katoCompatible22 (A := A) d)
    (hx : ∀ n : ℕ, ∃ y : katoCompatible22 (A := A) d, (p ^ n : ℕ) • y = x) :
    x = 0 := by
  apply Subtype.ext
  funext i
  apply sep i
  intro n
  obtain ⟨y,hy⟩ := hx n
  exact ⟨y.val i,congrArg (fun z : katoCompatible22 (A := A) d => z.val i) hy⟩

#print axioms katoHOneSeparated28
#print axioms katoCompatibleSeparated28
end Q484.Signed
