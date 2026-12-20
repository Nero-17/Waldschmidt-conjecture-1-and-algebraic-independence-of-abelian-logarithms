import Q484.HeightFull.MarkedIndependentOrder
import Q484.Geometry.NumberLocal
import Q484.HeightFull.LongFiniteIndex
import Q484.HeightComplex.RankArchDiskLongJet
namespace Q484.HeightFull
open Q484.Height Q484.HeightDisk Q484.Geometry PowerSeries WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8192
variable {K : Type} [Field K] [NumberField K] [DecidableEq K]
    (L : Type) [NontriviallyNormedField L] [CharZero L] [Algebra K L]
    [CompleteSpace L] [IsUltrametricDist L] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (M : WeierstrassCurve K) [M.IsElliptic]
local notation "τ" => algebraMap K L

theorem chosenJinIndex (H : AddSubgroup (M.map τ).toAffine.Point)
    (bound : ∀ P : (M.map τ).toAffine.Point, P ∈ H ↔
      P = 0 ∨ ∃ (x y : L) (h : (M.map τ).toAffine.Nonsingular x y),
        P = .some x y h ∧ (p:ℝ)^12 ≤ ‖x‖) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n : ℕ, n₀ ∣ n → ∀ P : M.toAffine.Point,
      jetPointMap M τ (n • P) ∈ H := by
  let F := numberLocal p K L
  let E := M.map (algebraMap K F)
  letI : E.IsElliptic := by
    constructor
    unfold E
    rw [WeierstrassCurve.map_Δ]
    exact M.isUnit_Δ.map _
  let j : E.toAffine.Point →+ (M.map τ).toAffine.Point := jetPointMap E (algebraMap F L)
  letI : ProperSpace F := numberLocal_proper p K L
  letI : Finite (E.toAffine.Point ⧸ H.comap j) :=
    longQuotientFinite E.toAffine (H.comap j) ((p:ℝ)^12) (by positivity) (by
      intro x y h hn
      apply le_of_not_ge
      intro hx
      apply hn
      apply (bound (j (.some x y h))).mpr
      right
      refine ⟨algebraMap F L x,algebraMap F L y,?_,?_,hx⟩
      · exact (WeierstrassCurve.Affine.map_nonsingular E.toAffine (algebraMap F L).injective x y).mpr h
      · rfl)
  letI := Fintype.ofFinite (E.toAffine.Point ⧸ H.comap j)
  refine ⟨Fintype.card (E.toAffine.Point ⧸ H.comap j),Fintype.card_pos,?_⟩
  rintro n ⟨a,rfl⟩ P
  have mem : Fintype.card (E.toAffine.Point ⧸ H.comap j) • jetPointMap M (algebraMap K F) P ∈ H.comap j := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change QuotientAddGroup.mk' (H.comap j) (_ • _) = 0
    rw [map_nsmul,card_nsmul_eq_zero]
  have comp : j (jetPointMap M (algebraMap K F) P) = jetPointMap M τ P := by
    cases P <;> rfl
  rw [Nat.mul_comm,mul_smul,map_nsmul,map_nsmul,← comp]
  apply H.nsmul_mem
  rw [← map_nsmul]
  exact mem

#print axioms chosenJinIndex
theorem chosenJinDeep [(M.map τ).IsElliptic]
    (D : WeierstrassCurve.Affine K) [D.IsElliptic]
    (h1 : D.a₁ = 0) (h2 : D.a₂ = 0) (h3 : D.a₃ = 0)
    (h4 : D.a₄ = -M.c₄/48) (h6 : D.a₆ = -M.c₆/864)
    (s4 : τ D.a₄ = -(M.map τ).c₄/48) (s6 : τ D.a₆ = -(M.map τ).c₆/864)
    (integral : ‖τ M.a₁‖ ≤ 1 ∧ ‖τ M.a₂‖ ≤ 1 ∧ ‖τ M.a₃‖ ≤ 1 ∧
      ‖τ M.a₄‖ ≤ 1 ∧ ‖τ M.a₆‖ ≤ 1) {I : Type} (P : I → D.Point) :
    ∃ W T : PowerSeries L, LongWEquation (M.map τ) W ∧
      derivative (X*T) = PowerSeries.subst (X*T) (longField (M.map τ) W) ∧
      ∃ H : AddSubgroup (M.map τ).toAffine.Point, ∃ e : parameterDisk p L ≃+ H,
      (∀ q : parameterDisk p L, (e q).val = longGroupPoint (M.map τ) W T q.val) ∧
      ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, m ∣ n → ∃ q : I → L,
      (∀ i, ‖q i‖ ≤ ((p:ℝ)^6)⁻¹) ∧ ∀ i,
        rankArchDiskLong D τ (M.map τ) h1 h2 h3 s4 s6 (n • P i) =
          longGroupPoint (M.map τ) W T (q i) := by
  obtain ⟨a₁,a₂,a₃,a₄,a₆⟩ := integral
  obtain ⟨W,T,hw,ht,H,e,he,hH⟩ := longGroupEquiv p (M.map τ) a₁ a₂ a₃ a₄ a₆
  obtain ⟨m,hm,mem⟩ := chosenJinIndex L p M H hH
  refine ⟨W,T,hw,ht,H,e,he,m,hm,?_⟩
  intro n hn
  let Y := (gridModelEquiv M.toAffine D h1 h2 h3 h4 h6).symm
  let u (i : I) : H := ⟨jetPointMap M τ (n • Y (P i)),mem n hn _⟩
  refine ⟨fun i => (e.symm (u i)).val,fun i => (e.symm (u i)).property,?_⟩
  intro i
  rw [rankArchDiskLongJet M D τ h1 h2 h3 h4 h6 s4 s6,map_nsmul,← he,e.apply_symm_apply]

#print axioms chosenJinDeep
theorem chosenJinDeepNe {I G : Type} [Fintype I] [AddCommGroup G]
    {P : I → G} (ind : LinearIndependent ℤ P)
    (inc : G →+ (M.map τ).toAffine.Point) (inj : Function.Injective inc)
    (n : ℕ) (hn : 0 < n) (W T : PowerSeries L) (q : I → L)
    (hR : ∀ i, inc (n • P i) = longGroupPoint (M.map τ) W T (q i)) :
    ∀ i, q i ≠ 0 := by
  intro i hi
  have he := hR i
  rw [hi,longGroupPoint_zero] at he
  apply markedIndependentZsmul ind i (n : ℤ) (Int.natCast_ne_zero.mpr hn.ne')
  simpa only [natCast_zsmul] using inj (he.trans (map_zero inc).symm)
#print axioms chosenJinDeepNe
end Q484.HeightFull
