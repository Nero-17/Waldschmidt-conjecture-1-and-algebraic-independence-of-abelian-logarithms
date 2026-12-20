import Q484.HeightFull.MarkedUnitLocalTotal

namespace Q484.HeightFull
open Q484.Height.MarkedUnit Real NumberField Q484.Local Q484.AddChange
open scoped Classical
variable {F G : Type} [Field F] [NumberField F] [AddCommGroup G] {g₂ g₃ : F}

theorem MarkedLocalEstimate.away
    {p : G →+ (markedShort g₂ g₃).Point} {κ : p.ker ≃+ Additive Fˣ}
    {W : (markedShort g₂ g₃).Point → G} {hW : ∀ x, p (W x) = x}
    {q : (markedShort g₂ g₃).Point} {t : Fin 3 → (markedShort g₂ g₃).Point}
    {a : Fin 4 → (markedShort g₂ g₃).Point} {d : Fin 4 → Fin 4 → Fin 4 → Fin 4 → (markedShort g₂ g₃).Point}
    {Dset : Set (markedShort g₂ g₃).Point}
    (h : MarkedLocalEstimate p κ W hW q t a d Dset)
    (v : FinitePlace F) (D : ℝ) (hD : 0 ≤ D)
    (hx : ∀ z, MarkedFixedValue q t Dset z → v z ≤ exp D)
    (Y₀ : G)
    (hu : ∀ z, MarkedFixedUnit p κ W hW a d Y₀ z → |modulus v.val z| ≤ D)
    (Y : G) (N m : ℕ) (hn : 0 < N) (hm : m ≤ N) (he : N • Y = m • Y₀)
    (h0 : p Y ≠ 0) (hp : p Y ≠ q) (hneg : p Y ≠ -q)
    (M : ℕ) (hM : 0 < M) (last : ∀ w ∈ slopeWindow q t, p Y+w ≠ 0 →
      v (markedX (p Y+w)) ≤ ((v (M:F))⁻¹)^2 * ((v (N:F))⁻¹)^2) :
    log (max 1 (max (v (markedCoordinate p κ W hW Y : F))
      (v ((markedCoordinate p κ W hW Y : F)⁻¹)))) ≤ 66*D+14*log ((v ((M*N:ℕ):F))⁻¹) := by
  obtain ⟨K,hK,hU,hA,σ,hσ⟩ := finiteRealization F v
  have hv : NumberField.place σ.toRingHom = v.val := by
    ext x
    exact hσ x
  have npos : 0 < v ((M*N:ℕ):F) := by rw [← hσ]; exact norm_pos_iff.mpr ((map_ne_zero σ).mpr (Nat.cast_ne_zero.mpr (Nat.mul_pos hM hn).ne'))
  have nv : v ((M*N:ℕ):F) ≤ 1 :=
    (show IsNonarchimedean v from fun x y => map_add_le_max v x y).apply_natCast_le_one (by simp) (map_one v)
  have hL := log_nonneg (one_le_inv₀ npos |>.mpr nv)
  have hvx : ∀ z, MarkedFixedValue q t Dset z → ‖σ.toRingHom z‖ ≤ exp D :=
    fun z hz => (hσ _).le.trans (hx z hz)
  have est : |modulus (NumberField.place σ.toRingHom) (markedCoordinate p κ W hW Y)| ≤
      66*D + 7*(2*log ((v ((M*N:ℕ):F))⁻¹)) + 9*0 := by
    refine h K σ.toRingHom D _ 0 hD (by positivity) (.inr ⟨hU,rfl⟩)
      (hvx _ (.inl rfl)) (hvx _ (.inr (.inl rfl))) ?_
      (fun x h => hvx _ (.inr (.inr (.inr (.inl ⟨x,h,rfl⟩)))))
      (fun w h hn => hvx _ (.inr (.inr (.inr (.inr ⟨w,h,hn,rfl⟩)))))
      (fun i j k r => by rw [hv]; exact hu _ (.inr ⟨i,j,k,r,rfl⟩)) Y₀ Y N m hn hm he
      (fun i => by rw [hv]; exact hu _ (.inl ⟨i,rfl⟩)) h0 hp hneg ?_
    · rw [← map_inv₀]
      exact hvx _ (.inr (.inr (.inl rfl)))
    · intro w hw nz
      have hnw := last w hw nz
      rw [← mul_pow,← mul_inv,← map_mul,← Nat.cast_mul] at hnw
      refine (hσ _).le.trans (hnw.trans ?_)
      rw [exp_add,two_mul,exp_add,exp_log (by positivity),← sq]
      exact le_mul_of_one_le_left (by positivity) (one_le_exp_iff.mpr hD)
  let z := (markedCoordinate p κ W hW Y : F)
  change |log ‖σ z‖| ≤ _ at est
  rw [hσ] at est
  have ep : 0 < v z := by
    rw [← hσ]
    exact norm_pos_iff.mpr ((map_ne_zero σ).mpr (Units.ne_zero _))
  apply (log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).mpr
  refine max_le (one_le_exp_iff.mpr (by positivity)) (max_le ?_ ?_)
  · exact (log_le_iff_le_exp ep).mp (by linarith [(abs_le.mp est).2])
  · change v (z⁻¹) ≤ _
    rw [map_inv₀]
    apply (log_le_iff_le_exp (by positivity)).mp
    rw [log_inv]
    linarith [(abs_le.mp est).1]

#print axioms MarkedLocalEstimate.away
end Q484.HeightFull


