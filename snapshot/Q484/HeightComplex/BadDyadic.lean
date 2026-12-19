import Q484.HeightComplex.BadLift

namespace Q484.Height
open Q484.Smooth Q484.Scales MarkedProjection
open scoped Classical
variable {d k m : ℕ} [NeZero (m^k)] {I : Type} [Fintype I]
  {J₀ : I → Type} [∀ i, Fintype (J₀ i)]

set_option maxHeartbeats 2400000 in
theorem hp_dyadic_geometry (A : FrameForms J₀ d) (E : EllipticChart J₀)
    (periods : FW.Periods) (S : I → Finset ℂ) (T : Finset (ℤ × ℤ))
    (ok : HpGrid d (m^k) → Prop) (p v : ℕ) (hd : 0 < d) (hv : 51 ≤ v)
    {B W : ℝ} (hb : 0 ≤ B) (hW : 1 ≤ W) (hWp : W ≤ (m : ℝ)^p) :
    let R := smoothR m
    let ε := (R^50)⁻¹
    1 ≤ R → ((m^k : ℕ) : ℝ)⁻¹ ≤ ε →
    18*(d : ℝ) + Fintype.card (HpLift S T)*(16*B+1)^2 ≤ R^10 →
    (∀ i x, ‖A.z i x‖ ≤ R*‖x‖) →
    (∀ x : Fin d → ℂ, ‖x‖ ≤ 2 → ∀ i, ∀ u ∈ S i, ∀ t ∉ T,
      4 ≤ ‖A.z i x - u - FW.period periods t‖) →
    (∀ i, ∀ u ∈ S i, ∀ t ∈ T, ∃ tube : Finset (HpGrid d (m^k)),
      (tube.card : ℝ) ≤ (16*B*ε + ((m^k : ℕ) : ℝ)⁻¹)^2 * Fintype.card (HpGrid d (m^k)) ∧
      ∀ x, dist (A.z i (hpComplexCenter x)) (u + FW.period periods t) ≤ 8*ε → x ∈ tube) →
    (∀ x : HpGrid d (m^k),
      (∀ i, FW.away periods (S i) (4*ε) (A.z i (hpComplexCenter x))) → ok x) →
    (∀ x : Fin d → ℂ, ‖x‖ ≤ 2 → (∀ i, FW.away periods (S i) (4*ε) (A.z i x)) →
      A.safe E x ∧ (∀ j, ‖A.chart E x j‖ ≤ W) ∧ ‖A.x x‖ ≤ R^v ∧
        ∀ i, ‖A.t i x - E.ζ (A.z i x)‖ ≤ R^v) →
    DyadicGeometry (m := m) (k := k) A E periods S ok p v ((R^v)⁻¹) := by
  intro R ε hr mesh size op outside count hok phys
  let r := (R^v)⁻¹
  have hR : 0 < R := by linarith
  have hε : 0 < ε := inv_pos.mpr (pow_pos hR _)
  have hr₀ : 0 < r := inv_pos.mpr (pow_pos hR _)
  have hr₁ : r ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hr)
  have hsmall : r*R ≤ ε := by
    have hpow := pow_le_pow_right₀ hr hv
    rw [show 51 = 50+1 from rfl,pow_succ] at hpow
    dsimp only [r,ε]
    field_simp
    nlinarith
  have hre : r ≤ ε := (le_mul_of_one_le_right hr₀.le hr).trans hsmall
  obtain ⟨bad,hbad,hcard,edge,away⟩ := hp_lift_rows (J := jetOrder m)
    A periods S T hr rfl mesh hsmall hb size op outside count
  obtain ⟨Ω,hdist,hu,cover⟩ := hp_open_grid hd bad hr₀ hre hr₁ edge
  let X := dyadicBallUnion Ω r r
  have hx (z) (hz : z ∈ X) : ∀ i, FW.away periods (S i) (4*ε) (A.z i z) := by
    obtain ⟨hn,x,hx,hclose⟩ := cover z hz
    exact away z hn x hx hclose
  have hphys := fun z (hz : z ∈ X) => phys z (cover z hz).1 (hx z hz)
  refine ⟨X,bad,Ω,r,r,ε,W,rfl,hbad,hcard,?_,hdist,hu,hW,hWp,hε,le_rfl,le_rfl,
    fun z hz => (hphys z hz).1,?_,fun z => (hphys z.val z.property).2.1,
    fun z hz => (hphys z hz).2.2⟩
  · intro x hx'
    apply hok
    apply hx
    exact ⟨hpRealCenter x,by linarith [hdist x hx'],Metric.mem_closedBall_self hr₀.le⟩
  · intro i z hz u hu' a
    exact le_trans (by linarith : 4*r ≤ 4*ε) (hx z hz i u hu' a)

#print axioms hp_dyadic_geometry
end Q484.Height
