import Q484.HeightFull.DivisionDistributionSigma

namespace Q484.Height.SigmaPeriods
open Filter Topology
open scoped Classical
noncomputable section

variable {S : ℂ → ℂ} {Λ η : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ η)
    {G T : Type} [AddCommGroup G] [Fintype T] (u : ℂ →+ G)
    (exactness : ∀ z, u z = 0 ↔ ∃ a, Λ a = z)
    (zeroes : ∀ z, S z = 0 ↔ u z = 0)
    (inj : Function.Injective Λ) (odd : ∀ z, S (-z) = -S z)

include h u exactness zeroes inj odd in
theorem division_sum_liouville {K : Type} [Field K] [Algebra K ℂ]
    (N : ℕ) (hN : 0 < N) (card : Fintype.card T + 1 = N^2)
    (v : T → ℂ) (fund : ∃ C : Set ℂ, IsCompact C ∧ ∀ w, ∃ z ∈ C, ∃ a, w = z + Λ a)
    (torsion : ∀ i, N • u (v i) = 0)
    (cover : ∀ g : G, N • g = 0 → ∃! i : Option T, u (i.elim 0 v) = g)
    (ζ : ℂ → ℂ) (ds : ∀ w, S w ≠ 0 → HasDerivAt S (ζ w*S w) w)
    (z t : ℂ) (hz : S (N*z) ≠ 0)
    (m : T → K) (b b₀ : K)
    (add : ∀ i, ζ (z+v i) = ζ z + ζ (v i) + algebraMap K ℂ (m i))
    (base : algebraMap K ℂ b = t-ζ z)
    (target : algebraMap K ℂ b₀ = N*t-ζ (N*z)) :
    ∑ i, m i = (N:K)^2*b-N*b₀ := by
  have eq (w : ℂ) (hw : S w ≠ 0) : extendedZeta S Λ η w = ζ w := by
    rw [extendedZeta,ite_eq_right hw,(ds w hw).deriv,mul_div_cancel_right₀ _ hw]
  have hn : N • u z ≠ 0 := by
    simpa only [← map_nsmul,nsmul_eq_mul] using mt (zeroes _).mpr hz
  have nz : S z ≠ 0 := mt (zeroes _).mp (fun e => hn (by rw [e,smul_zero]))
  have hv (i : T) : S (v i) ≠ 0 := by
    intro he
    obtain ⟨a,_,unique⟩ := cover 0 (smul_zero _)
    have ne := (unique (some i) ((zeroes _).mp he)).trans
      (unique none (map_zero u)).symm
    cases ne
  have hsum (i : T) : S (z+v i) ≠ 0 := by
    intro he
    have e := congrArg (fun a : G => N • a) ((zeroes _).mp he)
    simp only [map_add,smul_add,torsion,add_zero,smul_zero] at e
    exact hn e
  have all := h.sigma_zeta_liouville u exactness zeroes inj odd N hN
    (T := Option T) (by simpa using card) (fun i => i.elim 0 v) fund
    (by intro i; cases i with
        | none => simp
        | some i => exact torsion i) cover z
  rw [Fintype.sum_option,Fintype.sum_option] at all
  simp only [Option.elim_none,Option.elim_some,add_zero,h.extendedZeta_zero inj,
    zero_add,eq _ hz,eq _ nz,fun i => eq _ (hv i),fun i => eq _ (hsum i)] at all
  refine division_slope_sum N card ζ z t v m b b₀ ?_ add base target
  rw [Finset.sum_sub_distrib]
  linear_combination all

end
end Q484.Height.SigmaPeriods
