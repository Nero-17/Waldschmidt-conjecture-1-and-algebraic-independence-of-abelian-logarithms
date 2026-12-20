import Q484.HeightFull.RankStopSectionMarks
import Q484.Signed.CMPointDenSmall
import Q484.HeightDisk.YSeries
import Q484.HeightFull.MarkedOrbitChiNear
namespace Q484.Height
open Q484.Signed Q484.HeightDisk
open scoped Classical
local instance zSmallPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

theorem rankStopSectionZSmall (D : WeierstrassCurve.Affine ℤ)
    [top : ∀ w, TopologicalSpace (bernardiFibre D w)] [∀ w, IsTopologicalAddGroup (bernardiFibre D w)]
    [∀ w, CompactSpace (bernardiFibre D w)] [∀ w, T2Space (bernardiFibre D w)]
    [∀ w, TotallyDisconnectedSpace (bernardiFibre D w)]
    (topology : ∀ w, top w = rankProjectiveTopology D w) (p : Nat.Primes) :
    ∃ k : ℕ, 0 < k ∧ ∀ m : ℕ, k ∣ m →
    ∀ {I : Type} [LinearOrder I] (P : I → (D.map (Int.castRingHom ℚ)).Point),
    (∀ i, m • P i ≠ 0) →
    let z₀ := rankStopSectionZ D (fun i => m • P i)
    (∀ i, ‖(z₀ i : ℚ_[p.val])‖ ≤ ((p.val:ℝ)^25)⁻¹) ∧ (∀ i, z₀ i ≠ 0) := by
  have origin (w : Nat.Primes) : BernardiOrigin D w.val := by
    obtain ⟨x,y,z,cx,cy,cz,hx,hy,hz,hlift⟩ := rankAnalyticLift D topology w
    exact bernardi_actual_topology D w.val x y z cx cy cz hx hy hz hlift
  have hp := p.property.pos
  have hp1 : 1 < (p.val:ℝ) := by exact_mod_cast p.property.one_lt
  obtain ⟨k,hk,run⟩ := cm_point_den_small_one D origin p ((p.val:ℚ)^25)⁻¹ (by positivity)
  refine ⟨k,hk,?_⟩
  intro m hm I _ P hn z₀
  have bound (i : I) : ‖(z₀ i : ℚ_[p.val])‖ ≤ ((p.val:ℝ)^25)⁻¹ ∧ z₀ i ≠ 0 := by
    let A := m • P i
    let d := Nat.sqrt (bernardiX A).den
    have hd : ‖(d : ℚ_[p.val])‖ < ((p.val:ℝ)^25)⁻¹ := by
      rw [← Rat.cast_natCast d,Padic.eq_padicNorm]
      have hh := (Rat.cast_lt (K := ℝ)).mpr (run m hm (P i) (hn i))
      rw [Rat.cast_inv,Rat.cast_pow,Rat.cast_natCast] at hh
      exact hh
    have ht : 1 < (p.val:ℝ)^25 := one_lt_pow₀ hp1 (by decide)
    have hd2 := (pow_le_of_le_one (norm_nonneg _) (hd.trans (inv_lt_one_of_one_lt₀ ht)).le
      (by decide : (2:ℕ) ≠ 0)).trans_lt hd
    have he : max 1 ‖(bernardiX A : ℚ_[p.val])‖ * ‖(d : ℚ_[p.val])‖^2 = 1 :=
      cm_point_den_padic D A p
    have hx : (p.val:ℝ)^25 < ‖(bernardiX A : ℚ_[p.val])‖ := by
      by_contra! h
      have hh := mul_le_mul_of_nonneg_right (max_le ht.le h) (sq_nonneg ‖(d : ℚ_[p.val])‖)
      rw [← one_div,lt_div_iff₀ (by positivity),mul_comm] at hd2
      exact (lt_irrefl _) (he.symm.trans_le hh |>.trans_lt hd2)
    have hb := (norm_b₂_div_twelve p.val (D.b₂ : ℚ_[p.val])
      (IsUltrametricDist.norm_intCast_le_one _ _)).trans_lt
      ((pow_le_pow_right₀ hp1.le (by decide : 2 ≤ 25)).trans_lt hx)
    have hz : ‖(z₀ i : ℚ_[p.val])‖ = ‖(bernardiX A : ℚ_[p.val])‖⁻¹ := by
      change ‖(((bernardiX A + (D.b₂:ℚ)/12)⁻¹ : ℚ) : ℚ_[p.val])‖ = _
      push_cast
      rw [norm_inv,IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hb.ne',max_eq_left hb.le]
    refine ⟨hz.trans_le (inv_anti₀ (by positivity) hx.le),?_⟩
    intro h
    rw [h,Rat.cast_zero,norm_zero] at hz
    exact (inv_pos.mpr (lt_trans (by positivity) hx)).ne hz
  exact ⟨fun i => (bound i).1,fun i => (bound i).2⟩
#print axioms rankStopSectionZSmall
end Q484.Height


