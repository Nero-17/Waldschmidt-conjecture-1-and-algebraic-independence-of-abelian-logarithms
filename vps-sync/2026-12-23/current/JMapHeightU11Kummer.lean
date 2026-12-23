import Q484.Readout.Kummer
namespace Q484.Readout
variable {G A ι : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]
variable {N ℓ : ℕ}

/-- Bertrand, Theorem 5.2 and (i), p.19, at the chosen good prime.
The division point Q and period labels are fixed before the shear.
The same automorphism works for every marked row and every pure column. -/
theorem u11_fixed_root_rows [NeZero N] (hd : ℓ ∣ N) {Q R : A}
    (hQ : N • Q = R) (hR : ∀ σ : G, σ • R = R)
    (label : (ι → ZMod N) →+ A) (smallLabel : (ι → ZMod ℓ) →+ A)
    (hsurj : ∀ t : A, N • t = 0 → ∃ v, label v = t)
    (hinj : Function.Injective smallLabel)
    (hbasis : ∀ a : ι → ℕ, (N / ℓ) • label (fun i => (a i : ZMod N)) =
      smallLabel (fun i => (a i : ZMod ℓ)))
    (horbit : ∀ P : A, ℓ • P = R → ∀ t : A, ℓ • t = 0 →
      ∃ σ : G, (∀ y : A, N • y = 0 → σ • y = y) ∧ σ • P = P + t) :
    ∀ u : ι → ZMod ℓ, ∃ σ : G, (∀ y : A, N • y = 0 → σ • y = y) ∧
      ∃ v : ι → ZMod N, σ • Q - Q = label v ∧
        (fun i => ZMod.castHom hd (ZMod ℓ) (v i)) = u ∧
        ℓ • ((N / ℓ) • Q) = R ∧ N • (σ • Q) = R ∧
        ∀ (j : ℕ) (w : ι → ZMod N) (S : ι → ι → ZMod N),
          σ • (j • Q + label w) = j • Q + label (w + j • v) ∧
          ∀ i, σ • label (S i) = label (S i) := by
  intro u
  obtain ⟨σ, hfix, v, hv, hu⟩ := kummer_label_reduction hd hQ hR
    label smallLabel hsurj hinj hbasis horbit u
  refine ⟨σ, hfix, v, hv, hu, kummer_division_down hd hQ, ?_,
    kummer_row_action σ Q label hfix hv⟩
  have ht := kummer_difference_torsion σ hQ (hR σ)
  rw [smul_sub, hQ, sub_eq_zero] at ht
  exact ht
end Q484.Readout
