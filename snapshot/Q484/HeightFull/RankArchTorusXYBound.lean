import Q484.HeightComplex.RankArchDiskPreimage
import Q484.HeightFull.TorsionReceivePair
import Q484.HeightDisk.LongGroupEquiv
namespace Q484.Height
open Q484.HeightDisk Q484.HeightGrid Q484.Crystal PowerSeries
open scoped Classical
variable {A F L G : Type} [AddCommGroup A] [Field F] [NontriviallyNormedField L]
  [CharZero L] [IsUltrametricDist L] [CompleteSpace L] [AddCommGroup G]
set_option maxHeartbeats 2400000

private theorem rankXYIntegral (E : WeierstrassCurve L)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (P : E.toAffine.Point) (hx : ‖affineCoords E.toAffine P false‖ ≤ 1) :
    ‖affineCoords E.toAffine P true‖ ≤ 1 := by
  cases P with
  | zero => change ‖(0:L)‖ ≤ 1; simp
  | some x y e =>
    change ‖x‖ ≤ 1 at hx
    change ‖y‖ ≤ 1
    have add {u v : L} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) : ‖u+v‖ ≤ 1 :=
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu hv)
    have mul {u v : L} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) : ‖u*v‖ ≤ 1 := by
      rw [norm_mul]
      exact mul_le_one₀ hu (norm_nonneg _) hv
    have pow (n : ℕ) : ‖x^n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
    have eq : y^2 = (x^3+E.a₂*x^2+E.a₄*x+E.a₆) + -((E.a₁*x+E.a₃)*y) := by
      linear_combination (E.toAffine.equation_iff ..).mp e.1
    by_contra! hy
    have h : ‖y^2‖ ≤ ‖y‖ := by
      rw [eq]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        ((add (add (add (pow 3) (mul h2 (pow 2))) (mul h4 hx)) h6).trans hy.le) ?_)
      rw [norm_neg,norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (add (mul h1 hx) h3)
    rw [norm_pow,sq] at h
    exact (lt_mul_of_one_lt_right (zero_lt_one.trans hy) hy).not_ge h

private theorem rankXYTranslate (E : WeierstrassCurve L)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (P Q : E.toAffine.Point) (hp : P ≠ 0) (hq : Q ≠ 0) (hne : P+Q ≠ 0)
    (hi : ‖affineCoords E.toAffine (P+Q) false‖ ≤ 1)
    (ho : 1 < ‖affineCoords E.toAffine Q false‖) : ‖affineCoords E.toAffine P false‖ ≤ 1 := by
  by_contra! h
  let x := fun R => affineCoords E.toAffine R false
  let y := fun R => affineCoords E.toAffine R true
  have eq (R : E.toAffine.Point) (hr : R ≠ 0) : E.toAffine.Equation (x R) (y R) := by
    cases R with
    | zero => exact (hr rfl).elim
    | some _ _ e => exact e.1
  obtain ⟨yp,ap,bp,cp,_⟩ := long_ball_norm E h1 h2 h3 h4 h6 _ _ (eq P hp) h
  obtain ⟨yq,aq,bq,cq,_⟩ := long_ball_norm E h1 h2 h3 h4 h6 _ _ (eq Q hq) ho
  have lt := max_lt bp bq
  have h' := (longBallPointStep E.toAffine h1 h2 h3 h4 h6
    (ap.le.trans (le_max_left _ _)) lt P Q hp hq yp yq (le_max_left _ _)
    (cp.le.trans (pow_le_pow_left₀ ap.le (le_max_left _ _) 3)) (le_max_right _ _)
    (cq.le.trans (pow_le_pow_left₀ aq.le (le_max_right _ _) 3))).1
  obtain ⟨ne,bd⟩ := h'.resolve_left hne
  have small := bd.trans_lt (pow_lt_one₀ (ap.le.trans (le_max_left _ _)) lt (by decide : 3 ≠ 0))
  rw [norm_div,norm_one,div_lt_iff₀ (norm_pos_iff.mpr ne),one_mul] at small
  exact small.not_ge (rankXYIntegral E h1 h2 h3 h4 h6 _ hi)

theorem rankArchTorusXYBound (prime : ℕ) [hp : Fact prime.Prime] [NormedAlgebra ℚ_[prime] L]
    (E : WeierstrassCurve L) [E.IsElliptic] (W Z : PowerSeries L)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*Z) = PowerSeries.subst (X*Z) (longField E W))
    (H : AddSubgroup E.toAffine.Point) (e : parameterDisk prime L ≃+ H)
    (he : ∀ q : parameterDisk prime L, (e q).val = longGroupPoint E W Z q.val)
    (P : A →+ E.toAffine.Point) (inj : Function.Injective P)
    (σ : F →+* L) (x y : A → F)
    (hx : ∀ u, u ≠ 0 → σ (x u) = affineCoords E.toAffine (P u) false + E.b₂/12)
    (hy : ∀ u, u ≠ 0 → σ (y u) = 2*affineCoords E.toAffine (P u) true +
      E.a₁*affineCoords E.toAffine (P u) false + E.a₃)
    (c : A) (mark : c ≠ 0) (hc : P c ∈ H)
    (π : G →+ A) (good : G → Prop) {N : ℕ} (cop : ¬ prime ∣ N)
    (mem : ∀ i, good i → i ∈ rankArchDiskSubgroup π (H.comap P) N)
    (out : ∀ i, good i → π i ∉ H.comap P) :
    (∀ i, good i → ‖σ (x (π i))‖ ≤ (prime:ℝ)^2) ∧
    (∀ i, good i → ‖σ (y (π i))‖ ≤ (prime:ℝ)^2) ∧
    (∀ i, good i → x (π i) ≠ x c) := by
  have hp1 : 1 ≤ (prime:ℝ) := by exact_mod_cast hp.out.one_le
  obtain ⟨ha0,ha,ht,ha1,ht1,hb,_⟩ := modelCoefficients prime E W Z h1 h2 h3 h4 h6 hw hflow
  obtain ⟨hf,_⟩ := longUnits prime W⁻¹ Z E.a₁ E.b₂ ha0 ha ht ha1 ht1 hb
  have deep (R : E.toAffine.Point) (hr : R ∈ H) (nr : R ≠ 0) :
      1 < ‖affineCoords E.toAffine R false‖ := by
    obtain ⟨u,hu⟩ := e.surjective ⟨R,hr⟩
    have eq : R = longGroupPoint E W Z u.val := (congrArg Subtype.val hu).symm.trans (he u)
    have nu : u.val ≠ 0 := by intro h; apply nr; rw [eq,h,longGroupPoint_zero]
    have eqn : E.toAffine.Equation (longPointX E W Z u.val) (longPointY E W Z u.val) := by
      rw [WeierstrassCurve.Affine.equation_iff]
      linear_combination (longPoint prime E W Z h1 h2 h3 h4 h6 hw hflow u.val u.property nu).1
    by_contra! h
    apply integral_long_separation prime _ (hf.mono hp1 (le_self_pow₀ hp1 (by decide)))
      _ _ u.val h hb u.property nu
    rw [eq,longGroupPoint_some E W Z u.val nu eqn]
    rfl
  have nz (i : G) (hi : good i) : π i ≠ 0 :=
    fun h => out i hi (h.symm ▸ (H.comap P).zero_mem)
  have int (i : G) (hi : good i) : ‖affineCoords E.toAffine (P (π i)) false‖ ≤ 1 := by
    obtain ⟨a,u,kill,eq,na⟩ := rankArchDiskPreimage_split P e cop (mem i hi)
    have unit : ‖(N:L)‖ = 1 := by
      rw [← map_natCast (algebraMap ℚ_[prime] L) N,norm_algebraMap']
      exact Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr cop)
    have ai := torsion_long_integral E.toAffine h1 h2 h3 h4 h6 a (na (out i hi)) N kill unit
    by_cases hu : (e u).val = 0
    · rw [eq,hu,add_zero]; exact ai
    have sum : P (π i) + -(e u).val = a := by rw [eq,add_neg_cancel_right]
    exact rankXYTranslate E h1 h2 h3 h4 h6 _ _ ((map_ne_zero_iff P inj).mpr (nz i hi))
      (neg_ne_zero.mpr hu) (sum.trans_ne (na (out i hi))) (by rw [sum]; exact ai)
      (deep _ (H.neg_mem (e u).property) (neg_ne_zero.mpr hu))
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [hx _ (nz i hi)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ((int i hi).trans (one_le_pow₀ hp1)) (norm_b₂_div_twelve prime _ hb))
  · intro i hi
    rw [hy _ (nz i hi)]
    have htwo : ‖(2:L)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one L 2
    refine le_trans ?_ (one_le_pow₀ hp1)
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)) h3)
    · rw [norm_mul]
      exact mul_le_one₀ htwo (norm_nonneg _) (rankXYIntegral E h1 h2 h3 h4 h6 _ (int i hi))
    · rw [norm_mul]
      exact mul_le_one₀ h1 (norm_nonneg _) (int i hi)
  · intro i hi eq
    have h := congrArg σ eq
    rw [hx _ (nz i hi),hx c mark] at h
    have ht := int i hi
    rw [add_right_cancel h] at ht
    exact (deep _ hc ((map_ne_zero_iff P inj).mpr mark)).not_ge ht
#print axioms rankArchTorusXYBound
end Q484.Height
