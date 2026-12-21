import JPackSevenChartFlat
open Q484.Main
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem n7_away_zero {R X L : Type} [CommRing R] [Field L]
    (e : X → R →+* L) (sep : ∀ b, (∀ x, e x b = 0) → b = 0)
    (t : R) (y : Localization.Away t)
    (h : ∀ x, e x t ≠ 0 → ∀ F : Localization.Away t →+* L,
      (∀ b, F (algebraMap R (Localization.Away t) b) = e x b) → F y = 0) : y = 0 := by
  let m := algebraMap R (Localization.Away t)
  obtain ⟨⟨a,d⟩,ha⟩ := IsLocalization.surj (Submonoid.powers t) y
  change y * m d.val = m a at ha
  have hz : t * a = 0 := by
    apply sep
    intro x
    rw [map_mul]
    by_cases hx : e x t = 0
    · rw [hx,zero_mul]
    have hs : ∀ s : Submonoid.powers t, IsUnit (e x s.val) := by
      rintro ⟨b,hb⟩
      obtain ⟨n,rfl⟩ := hb
      change IsUnit (e x (t ^ n))
      rw [map_pow]
      exact (isUnit_iff_ne_zero.mpr hx).pow n
    let F : Localization.Away t →+* L :=
      IsLocalization.lift (M := Submonoid.powers t) (g := e x) hs
    have hf (b : R) : F (m b) = e x b := by
      unfold F m
      rw [IsLocalization.lift_eq]
    rw [← hf a,← ha,map_mul,h x hx F hf,zero_mul,mul_zero]
  have ht : IsUnit (m t) := IsLocalization.map_units (Localization.Away t)
    (⟨t,1,pow_one t⟩ : Submonoid.powers t)
  have hd : IsUnit (m d.val) := IsLocalization.map_units (Localization.Away t) d
  obtain ⟨v,hv⟩ := ht
  obtain ⟨w,hw⟩ := hd
  have hm : m t * m a = 0 := by rw [← map_mul,hz,map_zero]
  rw [← hv] at hm
  have hm' := congrArg (fun z => (↑v⁻¹ : Localization.Away t) * z) hm
  simp only [← mul_assoc,Units.inv_mul,one_mul,mul_zero] at hm'
  rw [hm',← hw] at ha
  have hy := congrArg (fun z => z * (↑w⁻¹ : Localization.Away t)) ha
  simpa only [mul_assoc,Units.mul_inv,mul_one,zero_mul] using hy

theorem n7_overlap_kernel {R X L O I : Type} [CommRing R] [Field L] [CommRing O]
    (e : X → R →+* L) (sep : ∀ b, (∀ x, e x b = 0) → b = 0)
    (t : R) (a : I → R) (c : O →+* R) (q : MvPolynomial I O)
    (u : Localization.Away t)
    (hu : algebraMap R (Localization.Away t) t * u = 1)
    (hdense : ∀ x, e x t ≠ 0 →
      n7_chart_map ((e x).comp c) (fun i => e x (a i) / e x t) q = 0) :
    let m := algebraMap R (Localization.Away t)
    n7_chart_map (m.comp c) (fun i => m (a i) * u) q = 0 := by
  intro m
  apply n7_away_zero e sep t
  intro x hx F hf
  have hv : F u = (e x t)⁻¹ := by
    apply mul_left_cancel₀ hx
    rw [mul_inv_cancel₀ hx,← hf t,← map_mul,hu,map_one]
  have he : F.comp (n7_chart_map (m.comp c) (fun i => m (a i) * u)) =
      n7_chart_map ((e x).comp c) (fun i => e x (a i) / e x t) := by
    apply MvPolynomial.ringHom_ext
    · intro b
      simp [n7_chart_map,m,hf]
    · intro i
      simp [n7_chart_map,m,hf,hv,div_eq_mul_inv]
  exact (DFunLike.congr_fun he q).trans (hdense x hx)

end Q484.PackSeven
