import Q484.Crystal.FrobResidue
import Q484.CrystalFull.LocalAlgebraic
import Q484.CrystalFull.JetModelBall

namespace Q484.SingleCrystal
open Q484.Crystal Q484.CrystalFull IsLocalRing MvPolynomial

theorem transportValuationPeriod {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (V : ValuationSubring K) {p : ℕ} (hp : p.Prime) [CharP (ResidueField V) p]
    (r₀ : ℕ) (hr₀ : 0 < r₀) (s : Finset V) :
    ∃ r : ℕ, r₀ ∣ r ∧ 1 < p^r ∧ ∀ x ∈ s, (residue V x)^(p^r) = residue V x := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  letI : Algebra (ZMod p) (ResidueField V) := ZMod.algebra _ _
  letI := residue_algebraic_over_field V (ZMod p)
  obtain ⟨m,hm,h⟩ := common_frob_period p (s.image (residue V))
  refine ⟨r₀*m,dvd_mul_right _ _,one_lt_pow₀ hp.one_lt (Nat.mul_pos hr₀ hm).ne',?_⟩
  intro x hx
  have he := h _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
  clear hr₀
  induction r₀ with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,pow_add,pow_mul,ih,he]

theorem transportPowerPeriod {K : Type*} [NormedField K] [IsUltrametricDist K]
    [CharZero K] [Algebra.IsAlgebraic ℚ K] {ι σ τ : Type*} [Finite ι] [Finite τ]
    {p : ℕ} (hp : p.Prime) (hsmall : ‖(p:K)‖ < 1) (r₀ : ℕ) (hr₀ : 0 < r₀)
    (P D : ι → MvPolynomial σ (traceTransportBall K)) (u : τ → traceTransportBall K) :
    ∃ r : ℕ, r₀ ∣ r ∧ 1 < p^r ∧
      (∀ i j, ‖((P i).coeff j : K) ^ (p^r) - ((P i).coeff j : K)‖ < 1) ∧
      (∀ i j, ‖((D i).coeff j : K) ^ (p^r) - ((D i).coeff j : K)‖ < 1) ∧
      ∀ i, ‖(u i : K)^(p^r) - (u i : K)‖ < 1 := by
  classical
  letI := Fintype.ofFinite ι
  letI := Fintype.ofFinite τ
  let V : ValuationSubring K := .ofSubring (traceTransportBall K) fun x => by
    change ‖x‖ ≤ 1 ∨ ‖x⁻¹‖ ≤ 1
    rw [norm_inv]
    exact or_iff_not_imp_left.mpr fun h => inv_le_one_of_one_le₀ (le_of_not_ge h)
  have hz : (p : ResidueField V) = 0 := by
    rw [← map_natCast (residue V)]
    exact (jetModelBall_residue_zero_iff (p : traceTransportBall K)).mpr (by simpa using hsmall)
  letI : CharP (ResidueField V) p := by
    rw [← CharP.ringChar_of_prime_eq_zero hp hz]
    infer_instance
  let cols (A : ι → MvPolynomial σ (traceTransportBall K)) :=
    Finset.univ.biUnion fun i => (A i).support.image fun d => (A i).coeff d
  let s := cols P ∪ cols D ∪ Finset.univ.image u
  obtain ⟨r,hd,hq,h⟩ := transportValuationPeriod V hp r₀ hr₀ s
  have small (x : traceTransportBall K) (hx : x ∈ s) : ‖(x : K)^(p^r) - (x : K)‖ < 1 := by
    apply (jetModelBall_residue_eq_iff (x^(p^r)) x).mp
    rw [map_pow]
    exact h x hx
  have poly (A : ι → MvPolynomial σ (traceTransportBall K)) (ha : cols A ⊆ s) (i : ι) (j : σ →₀ ℕ) :
      ‖((A i).coeff j : K) ^ (p^r) - ((A i).coeff j : K)‖ < 1 := by
    by_cases hj : j ∈ (A i).support
    · exact small _ (ha (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨j,hj,rfl⟩⟩))
    · rw [notMem_support_iff.mp hj]
      simp [zero_pow (show p^r ≠ 0 by omega)]
  exact ⟨r,hd,hq,poly P (fun _ hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)),
    poly D (fun _ hx => Finset.mem_union_left _ (Finset.mem_union_right _ hx)),
    fun i => small _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))⟩

#print axioms transportPowerPeriod
end Q484.SingleCrystal
