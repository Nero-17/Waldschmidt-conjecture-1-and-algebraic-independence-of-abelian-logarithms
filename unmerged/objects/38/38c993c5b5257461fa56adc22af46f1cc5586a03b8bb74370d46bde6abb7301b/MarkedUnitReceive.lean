import Q484.HeightFull.MarkedUnitBaseBudget

namespace Q484.HeightFull
open Q484.Height.MarkedUnit Real
open scoped Classical
variable {F G : Type} [Field F] [CharZero F] [AddCommGroup G] {g₂ g₃ : F}

theorem MarkedLocalEstimate.receive
    {p : G →+ (markedShort g₂ g₃).Point} {κ : p.ker ≃+ Additive Fˣ}
    {W : (markedShort g₂ g₃).Point → G} {hW : ∀ x, p (W x) = x}
    {q : (markedShort g₂ g₃).Point} {t : Fin 3 → (markedShort g₂ g₃).Point}
    {a : Fin 4 → (markedShort g₂ g₃).Point} {d : Fin 4 → Fin 4 → Fin 4 → Fin 4 → (markedShort g₂ g₃).Point}
    {Dset : Set (markedShort g₂ g₃).Point}
    (h : MarkedLocalEstimate p κ W hW q t a d Dset)
    {K : Type} [NormedField K] [IsUltrametricDist K] (τ : F →+* K)
    (D b : ℝ) (hD : 0 ≤ D) (hb : 1 ≤ b)
    (hg : ‖τ (g₂/4)‖ ≤ exp D) (hc : ‖τ g₃‖ ≤ exp D) (hr : ‖(τ (markedY q))⁻¹‖ ≤ exp D)
    (hd : ∀ z ∈ Dset, ‖τ (markedX z)‖ ≤ exp D)
    (hw : ∀ w ∈ slopeWindow q t, w ≠ 0 → ‖τ (markedX w)‖ ≤ exp D)
    (hconst : ∀ i j k r, |modulus (NumberField.place τ) (sectionConstant p κ W hW
        (a i) (a j) (a k) (d i j k r))| ≤ D)
    (Y₀ Y : G) (N m : ℕ) (hn : 0 < N) (hm : m ≤ N) (he : N • Y = m • Y₀)
    (hy : ∀ i, |modulus (NumberField.place τ) (sectionUnit p κ (translatedSection W)
        (translatedSection_proj p W hW) (a i) Y₀)| ≤ D)
    (h0 : p Y ≠ 0) (hp : p Y ≠ q) (hneg : p Y ≠ -q)
    (last : ∀ w ∈ slopeWindow q t, p Y+w ≠ 0 → ‖τ (markedX (p Y+w))‖ ≤ b^12) :
    ‖τ (markedCoordinate p κ W hW Y : F)‖ ≤ exp (66*D)*b^84 ∧
    ‖(τ (markedCoordinate p κ W hW Y : F))⁻¹‖ ≤ exp (66*D)*b^84 := by
  have pos : 0 < b := zero_lt_one.trans_le hb
  have aux := h K τ D (log (b^12)) 0 hD (log_nonneg (one_le_pow₀ hb))
    (.inr ⟨inferInstance,rfl⟩) hg hc hr hd hw hconst Y₀ Y N m hn hm he hy h0 hp hneg
    (fun w hw' nz => (last w hw' nz).trans (by
      rw [exp_add,exp_log (by positivity)]
      exact le_mul_of_one_le_left (by positivity) (one_le_exp_iff.mpr hD)))
  let z := τ (markedCoordinate p κ W hW Y : F)
  have nz : z ≠ 0 := (map_ne_zero τ).mpr (Units.ne_zero _)
  change |log ‖z‖| ≤ _ at aux
  have e : exp (66*D + 7*log (b^12) + 9*0) = exp (66*D)*b^84 := by
    rw [mul_zero,add_zero,exp_add,show (7 : ℝ) = ↑(7 : ℕ) by norm_num,exp_nat_mul,
      exp_log (by positivity),← pow_mul]
  rw [← e]
  constructor
  · exact (log_le_iff_le_exp (norm_pos_iff.mpr nz)).mp (abs_le.mp aux).2
  · apply (log_le_iff_le_exp (norm_pos_iff.mpr (inv_ne_zero nz))).mp
    rw [norm_inv,log_inv]
    exact neg_le.mp (abs_le.mp aux).1

#print axioms MarkedLocalEstimate.receive
end Q484.HeightFull
