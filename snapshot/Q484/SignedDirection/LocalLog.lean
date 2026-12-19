import Q484.Height.BernardiActualGlobal
import Q484.Height.BernardiLocalLog

namespace Q484.Signed
open Filter Topology Q484.Height
open scoped Classical

theorem local_log_fixed_multiple {G E K : Type*} [AddCommGroup G] [AddCommGroup E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [CompactSpace E]
    [T2Space E] [TotallyDisconnectedSpace E] [Field K] [CharZero K]
    (f : G →+ E) (l : E → K) (q : G →+ K)
    (hq : ∀ᶠ A in comap f (𝓝 0), q A = l (f A)) :
    ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, 0 < n → m ∣ n →
      ∀ A : G, q A = l (f (n • A)) / (n : K) := by
  obtain ⟨U,hu,agree⟩ := bernardi_neighborhood f hq
  let H := U.comap f
  let _ : H.FiniteIndex := bernardi_comap_finiteIndex f U hu
  obtain ⟨m,hm,h⟩ := common_local_multiple (A := fun _ : Unit => G) (fun _ => H)
  refine ⟨m,hm,?_⟩
  rintro n hn ⟨k,rfl⟩ A
  have mem : f ((m*k) • A) ∈ U := by
    rw [mul_smul]
    exact h () (k • A)
  have eq : q ((m*k) • A) = l (f ((m*k) • A)) := agree _ mem
  rw [← eq, map_nsmul, nsmul_eq_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

theorem actual_log_fixed_multiple (W : WeierstrassCurve.Affine ℤ) (p : ℕ) [Fact p.Prime]
    {P : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) P)
    [TopologicalSpace (W.map (Int.castRingHom ℚ_[p])).Point]
    [IsTopologicalAddGroup (W.map (Int.castRingHom ℚ_[p])).Point]
    [CompactSpace (W.map (Int.castRingHom ℚ_[p])).Point]
    [T2Space (W.map (Int.castRingHom ℚ_[p])).Point]
    [TotallyDisconnectedSpace (W.map (Int.castRingHom ℚ_[p])).Point]
    (q : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p])
    (hq : ∀ᶠ A in comap (bernardiActualPoint W p) (𝓝 0),
      q A = bernardiActualLog W p d (bernardiActualPoint W p A)) :
    (∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, 0 < n → m ∣ n → ∀ A,
      q A = bernardiActualLog W p d (bernardiActualPoint W p (n • A)) / (n : ℚ_[p])) ∧
    ∀ q' : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p],
      (∀ᶠ A in comap (bernardiActualPoint W p) (𝓝 0),
        q' A = bernardiActualLog W p d (bernardiActualPoint W p A)) → q' = q := by
  have eq := local_log_fixed_multiple (bernardiActualPoint W p) (bernardiActualLog W p d) q hq
  refine ⟨eq,?_⟩
  intro q' hq'
  obtain ⟨m,hm,h⟩ := eq
  obtain ⟨k,hk,h'⟩ := local_log_fixed_multiple (bernardiActualPoint W p)
    (bernardiActualLog W p d) q' hq'
  apply AddMonoidHom.ext
  intro A
  exact (h' (m*k) (Nat.mul_pos hm hk) (dvd_mul_left k m) A).trans
    (h (m*k) (Nat.mul_pos hm hk) (dvd_mul_right m k) A).symm

#print axioms actual_log_fixed_multiple
end Q484.Signed
