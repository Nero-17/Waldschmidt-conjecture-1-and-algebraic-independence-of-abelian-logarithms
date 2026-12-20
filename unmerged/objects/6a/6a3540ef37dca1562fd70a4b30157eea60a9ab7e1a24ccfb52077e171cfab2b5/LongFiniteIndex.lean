import Q484.Height.BernardiSmoothProduct
import Q484.Height.BernardiSumProduct
import Q484.HeightDisk.LongGroupEquiv
namespace Q484.Height
open WeierstrassCurve.Affine Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [DecidableEq K]
set_option maxHeartbeats 1800000
theorem longDiagonal (W : WeierstrassCurve.Affine K) [W.IsElliptic] (x : K) :
    0 < ‖bernardiSumNum W x x‖ + ‖bernardiProdNum W x x‖ := by
  by_cases h : bernardiSumNum W x x = 0
  · let y := -(W.a₁*x+W.a₃)/2
    have e := bernardiSumNum_diag W x y
    rw [show 2*y+W.a₁*x+W.a₃ = 0 by unfold y; ring,h] at e
    have eq : W.Equation x y := by
      rw [equation_iff]
      linear_combination -e / 4
    have ne := (bernardiSmoothProduct_diag W (equation_iff_nonsingular.mp eq)).resolve_left (not_not.mpr h)
    exact add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_pos_iff.mpr ne)
  exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr h) (norm_nonneg _)

theorem longCoordGap (W : WeierstrassCurve.Affine K) (H : AddSubgroup W.Point)
    (R : ℝ) (hr : 0 ≤ R)
    (bound : ∀ (x y : K) (h : W.Nonsingular x y), Point.some x y h ∉ H → ‖x‖ ≤ R)
    {x y u v : K} (a : W.Nonsingular x y) (b : W.Nonsingular u v)
    (ha : Point.some x y a + Point.some u v b ∉ H)
    (hs : Point.some x y a - Point.some u v b ∉ H) :
    ‖bernardiSumNum W x u‖ + ‖bernardiProdNum W x u‖ ≤ (R+R+R*R)*‖x-u‖^2 := by
  have ne : x ≠ u := by
    intro e
    rcases (Point.X_eq_iff (h₁ := a) (h₂ := b)).mp e with eq|eq
    · exact hs (by rw [eq,sub_self]; exact H.zero_mem)
    · exact ha (by rw [eq,neg_add_cancel]; exact H.zero_mem)
  have nn : ¬(x=u ∧ y=W.negY u v) := fun h => ne h.1
  have nm : ¬(x=u ∧ y=W.negY u (W.negY u v)) := fun h => ne h.1
  rw [Point.add_some nn] at ha
  rw [sub_eq_add_neg,Point.neg_some,Point.add_some nm] at hs
  have hp := bound _ _ _ ha
  have hm := bound _ _ _ hs
  have h1 := (norm_add_le _ _).trans (add_le_add hp hm)
  have h2 := mul_le_mul hp hm (norm_nonneg _) hr
  rw [← norm_mul] at h2
  rw [bernardi_addX_sum W a.1 b.1 ne] at h1
  rw [bernardi_addX_product W a.1 b.1 ne] at h2
  rw [norm_div,norm_pow] at h1 h2
  have pos := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne)) 2
  rw [add_mul (R+R)]
  exact add_le_add ((div_le_iff₀ pos).mp h1) ((div_le_iff₀ pos).mp h2)
#print axioms longCoordGap

theorem longQuotientFinite [ProperSpace K] (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (H : AddSubgroup W.Point) (R : ℝ) (hr : 0 ≤ R)
    (bound : ∀ (x y : K) (h : W.Nonsingular x y), Point.some x y h ∉ H → ‖x‖ ≤ R) :
    Finite (W.Point ⧸ H) := by
  by_contra! hi
  let f := Infinite.natEmbedding (W.Point ⧸ H)
  let g (n : ℕ) := f (n+1) - f 0
  have inj : Function.Injective g := fun i j e =>
    Nat.succ.inj (f.injective (sub_left_inj.mp e))
  have obtainPt (n : ℕ) : ∃ x y, ∃ h : W.Nonsingular x y,
      QuotientAddGroup.mk' H (Point.some x y h) = g n ∧ ‖x‖ ≤ R := by
    obtain ⟨P,hP⟩ := QuotientAddGroup.mk'_surjective H (g n)
    have hn : P ∉ H := by
      intro h
      have ez : QuotientAddGroup.mk' H P = 0 := (QuotientAddGroup.eq_zero_iff _).mpr h
      exact Nat.succ_ne_zero n (f.injective (sub_eq_zero.mp (hP.symm.trans ez)))
    cases P with
    | zero => exact (hn H.zero_mem).elim
    | some x y h => exact ⟨x,y,h,hP,bound _ _ _ hn⟩
  choose x y a eq bd using obtainPt
  obtain ⟨z,_,φ,hφ,hz⟩ := (isCompact_closedBall (0:K) R).tendsto_subseq
    (x := x) (fun i => by simpa [Metric.mem_closedBall] using bd i)
  have close (k : ℕ) (hk : 0 < k) :
      ∀ᶠ n in atTop, g (φ n) = -g (φ (n+k)) := by
    have ht : Tendsto (fun n => (x (φ n), x (φ (n+k)))) atTop (𝓝 (z,z)) :=
      hz.prodMk_nhds (hz.comp (tendsto_add_atTop_nat k))
    have ev : ∀ᶠ a : K × K in 𝓝 (z,z),
        (R+R+R*R)*‖a.1-a.2‖^2 < ‖bernardiSumNum W a.1 a.2‖ + ‖bernardiProdNum W a.1 a.2‖ := by
      apply ContinuousAt.eventually_lt
      · fun_prop
      · unfold bernardiSumNum bernardiProdNum; fun_prop
      · simpa using longDiagonal W z
    filter_upwards [ht.eventually ev] with n h
    by_contra hneg
    apply (not_le.mpr h)
    apply longCoordGap W H R hr bound (a (φ n)) (a (φ (n+k)))
    · intro e
      have ez := (QuotientAddGroup.eq_zero_iff (N := H) _).mpr e
      change QuotientAddGroup.mk' H _ = 0 at ez
      rw [map_add,eq,eq] at ez
      exact hneg (eq_neg_of_add_eq_zero_left ez)
    · intro e
      have ez := (QuotientAddGroup.eq_zero_iff (N := H) _).mpr e
      change QuotientAddGroup.mk' H _ = 0 at ez
      rw [map_sub,eq,eq] at ez
      have := hφ.injective (inj (sub_eq_zero.mp ez))
      omega
  obtain ⟨n,e₁,e₂⟩ := ((close 1 (by decide)).and (close 2 (by decide))).exists
  have := hφ.injective (inj (neg_injective (e₁.symm.trans e₂)))
  omega

#print axioms longQuotientFinite

theorem longUniformMultiple (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] (E : WeierstrassCurve K) [E.IsElliptic]
    (H : AddSubgroup E.toAffine.Point)
    (hH : ∀ P : E.toAffine.Point, P ∈ H ↔
          P = 0 ∨ ∃ (x y : K) (h : E.toAffine.Nonsingular x y),
            P = .some x y h ∧ (p:ℝ)^12 ≤ ‖x‖) :
    ∃ m : ℕ, 0 < m ∧ ∀ P : E.toAffine.Point, m • P ∈ H := by
  letI : ProperSpace K := FiniteDimensional.proper ℚ_[p] K
  letI : Finite (E.toAffine.Point ⧸ H) := longQuotientFinite E.toAffine H ((p:ℝ)^12)
    (by positivity) (fun x y h hn => le_of_not_ge fun e => hn ((hH _).mpr (.inr ⟨x,y,h,rfl,e⟩)))
  refine ⟨Nat.card (E.toAffine.Point ⧸ H),Nat.card_pos,fun P => ?_⟩
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change QuotientAddGroup.mk' H _ = 0
  rw [map_nsmul]
  letI := Fintype.ofFinite (E.toAffine.Point ⧸ H)
  rw [Nat.card_eq_fintype_card]
  exact card_nsmul_eq_zero
#print axioms longUniformMultiple
end Q484.Height


