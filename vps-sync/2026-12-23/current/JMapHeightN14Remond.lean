import Q484.Mixed.Kummer
import Q484.Readout.Kummer

namespace Q484.Mixed
open Q484.Readout
variable {A G ι : Type*} [AddCommGroup A] [Group G] [DistribMulAction G A]

/-- CD Theorem 17, (7.1) and Appendix A, specialized to the dense point R.
The translation inclusion is taken over the N-torsion field. -/
theorem n14_remond_fixed (R : A)
    (divisible : ∀ n : ℕ, 0 < n → ∀ v : A, ∃ t : A, n • t = v)
    (remond : ∃ c : ℕ, 0 < c ∧ ∀ N : ℕ, 0 < N → ∀ Q : A, N • Q = R →
      ∀ t : A, N • t = 0 → ∃ σ : G, (∀ y : A, N • y = 0 → σ • y = y) ∧
        σ • Q = Q + c • t) :
    ∃ c : ℕ, 0 < c ∧ ∀ (N ℓ : ℕ) [NeZero N], ℓ.Prime → ¬ ℓ ∣ c →
      ∀ (hd : ℓ ∣ N) (Q : A), N • Q = R →
      ∀ (label : (ι → ZMod N) →+ A) (small : (ι → ZMod ℓ) →+ A),
      (∀ t : A, N • t = 0 → ∃ v, label v = t) → Function.Injective small →
      (∀ a : ι → ℕ, (N / ℓ) • label (fun i => (a i : ZMod N)) =
        small (fun i => (a i : ZMod ℓ))) →
      ∀ u : ι → ZMod ℓ, ∃ (σ : G) (v : ι → ZMod N),
        (fun i => ZMod.castHom hd (ZMod ℓ) (v i)) = u ∧
        ∀ (j : ℕ) (w : ι → ZMod N) (S : ι → ι → ZMod N),
          σ • (j • Q + label w) = j • Q + label (w + j • v) ∧
          ∀ i, σ • label (S i) = label (S i) := by
  obtain ⟨c,hc,hcN⟩ := remond
  refine ⟨c,hc,?_⟩
  intro N ℓ hN hp hbad hd Q hQ label small onto inj basis u
  have pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨z,hz,hcz⟩ := Q484.Criterion.kummer_coprime
    (hp.coprime_iff_not_dvd.mpr hbad).symm (small u) (kummer_label_torsion small u)
  obtain ⟨t,ht⟩ := divisible (N / ℓ) (Nat.div_pos (Nat.le_of_dvd pos hd) hp.pos) z
  have htN : N • t = 0 := (Q484.Criterion.kummer_division hd t).symm.trans (by rw [ht,hz])
  obtain ⟨σ,hfix,hmove⟩ := hcN N pos Q hQ t htN
  obtain ⟨v,hv⟩ := onto (c • t) (by rw [smul_comm,htN,smul_zero])
  have diff : σ • Q - Q = label v := by rw [hmove,add_sub_cancel_left,hv]
  refine ⟨σ,v,inj ?_,kummer_row_action σ Q label hfix diff⟩
  rw [← kummer_label_cast hd label small basis v,hv,smul_comm,ht,hcz]
end Q484.Mixed
