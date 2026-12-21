import Q484.SingleCrystal.ChainManyDyadicGeometry
import Q484.HeightComplex.BadAxes
import Q484.HeightComplex.BadDual
import Q484.HeightComplex.BadDyadic
import Q484.HeightComplex.PeriodTruncation
import Q484.HeightComplex.ChartPhysicalBound

namespace Q484.Height
open Q484.Smooth Q484.Scales MarkedProjection
open scoped Classical
variable {d N J : ℕ} [NeZero N] {I : Type} [Fintype I] {J₀ : I → Type}


set_option maxHeartbeats 2200000 in
theorem hp_many_lift_rows (A : FrameForms J₀ d) (periods : I → FW.Periods)
    (S : I → Finset ℂ) (T : Finset (ℤ × ℤ)) {B R ε r : ℝ}
    (hr : 1 ≤ R) (he : ε = (R^50)⁻¹) (mesh : (N : ℝ)⁻¹ ≤ ε)
    (hsmall : r*R ≤ ε) (hb : 0 ≤ B)
    (size : 18*(d : ℝ) + Fintype.card (HpLift S T)*(16*B+1)^2 ≤ R^10)
    (op : ∀ i x, ‖A.z i x‖ ≤ R*‖x‖)
    (outside : ∀ x : Fin d → ℂ, ‖x‖ ≤ 2 → ∀ i, ∀ u ∈ S i, ∀ t ∉ T,
      4 ≤ ‖A.z i x - u - FW.period (periods i) t‖)
    (count : ∀ i, ∀ u ∈ S i, ∀ t ∈ T, ∃ tube : Finset (HpGrid d N),
      (tube.card : ℝ) ≤ (16*B*ε + (N : ℝ)⁻¹)^2 * Fintype.card (HpGrid d N) ∧
      ∀ x, dist (A.z i (hpComplexCenter x)) (u + FW.period (periods i) t) ≤ 8*ε → x ∈ tube) :
    ∃ bad : Finset (HpGrid d N),
      Fintype.card (JetIndex d J) * bad.card ≤ hpDeleted d N J R ∧
      bad.card * ⌊R⌋₊^40 ≤ Fintype.card (HpGrid d N) ∧
      (∀ x ∉ bad, ∀ i, 8*ε ≤ hpRealCenter x i ∧ hpRealCenter x i ≤ 1-8*ε) ∧
      ∀ z : Fin d → ℂ, ‖z‖ ≤ 2 → ∀ x ∉ bad, dist z (hpComplexCenter x) ≤ 4*r →
        ∀ i, FW.away (periods i) (S i) (4*ε) (A.z i z) := by
  have hR : 0 < R := by linarith
  have he1 : ε ≤ 1 := by rw [he]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hr)
  let pole (a : HpLift S T) := a.1.2.val + FW.period (periods a.1.1) a.2.val
  let zed (_ : Unit) (a : HpLift S T) (x : HpGrid d N) (y : Fin d → ℂ) :=
    A.z a.1.1 (hpComplexCenter x + y)
  choose tube htube hmem using fun a : HpLift S T =>
    count a.1.1 a.1.2.val a.1.2.property a.2.val a.2.property
  have sep (v : Unit) (a : HpLift S T) (x : HpGrid d N) (hx : x ∉ tube a) :
      8*ε ≤ dist (zed v a x 0) (pole a) := by
    dsimp only [zed,pole]
    rw [add_zero]
    exact (lt_of_not_ge fun h => hx (hmem a x h)).le
  have lip (v : Unit) (a : HpLift S T) (x : HpGrid d N) (y : Fin d → ℂ) :
      dist (zed v a x 0) (zed v a x y) ≤ R * dist y 0 := by
    simpa [zed,map_add,dist_eq_norm] using op a.1.1 y
  obtain ⟨_,_,bad,hbad⟩ := hp_point_bad_rows (J := J) (c := 0) (C := 5)
    (0 : Fin d → ℂ) zed (fun _ => pole) (fun _ => tube) hr (by decide : 50 ≤ 50)
    he mesh hb size (by norm_num; linarith) (by positivity : 0 < 4/R) hR.le
    (by field_simp <;> norm_num) (fun _ => htube) sep (fun v a x _ y _ => lip v a x y)
  obtain ⟨h₁,h₂,good⟩ := hbad ()
  refine ⟨bad (),h₁,h₂,fun x hx => (good x hx).1,?_⟩
  intro z hz x hx hclose i u hu t
  by_cases ht : t ∈ T
  · let a : HpLift S T := (⟨i,⟨u,hu⟩⟩,⟨t,ht⟩)
    have hy : z - hpComplexCenter x ∈ Metric.closedBall (0 : Fin d → ℂ) (4/R*ε) := by
      rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
      refine hclose.trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hR]
      linarith
    have h := (good x hx).2 a _ hy
    simpa only [zed,pole,a,add_sub_cancel,add_sub_cancel_left,add_sub_cancel_right,dist_eq_norm,← sub_sub] using h
  · exact le_trans (by linarith : 4*ε ≤ 4) (outside z hz i u hu t ht)

end Q484.Height
namespace Q484.Height
open Q484.Smooth Q484.Scales MarkedProjection
open scoped Classical
variable {d k m : ℕ} [NeZero (m^k)] {I : Type} [Fintype I]
  {J₀ : I → Type} [∀ i, Fintype (J₀ i)]

set_option maxHeartbeats 2400000 in
theorem hp_many_dyadic_geometry (A : FrameForms J₀ d) (E : I → EllipticChart J₀)
    (periods : I → FW.Periods) (S : I → Finset ℂ) (T : Finset (ℤ × ℤ))
    (ok : HpGrid d (m^k) → Prop) (p v : ℕ) (hd : 0 < d) (hv : 51 ≤ v)
    {B W : ℝ} (hb : 0 ≤ B) (hW : 1 ≤ W) (hWp : W ≤ (m : ℝ)^p) :
    let R := smoothR m
    let ε := (R^50)⁻¹
    1 ≤ R → ((m^k : ℕ) : ℝ)⁻¹ ≤ ε →
    18*(d : ℝ) + Fintype.card (HpLift S T)*(16*B+1)^2 ≤ R^10 →
    (∀ i x, ‖A.z i x‖ ≤ R*‖x‖) →
    (∀ x : Fin d → ℂ, ‖x‖ ≤ 2 → ∀ i, ∀ u ∈ S i, ∀ t ∉ T,
      4 ≤ ‖A.z i x - u - FW.period (periods i) t‖) →
    (∀ i, ∀ u ∈ S i, ∀ t ∈ T, ∃ tube : Finset (HpGrid d (m^k)),
      (tube.card : ℝ) ≤ (16*B*ε + ((m^k : ℕ) : ℝ)⁻¹)^2 * Fintype.card (HpGrid d (m^k)) ∧
      ∀ x, dist (A.z i (hpComplexCenter x)) (u + FW.period (periods i) t) ≤ 8*ε → x ∈ tube) →
    (∀ x : HpGrid d (m^k),
      (∀ i, FW.away (periods i) (S i) (4*ε) (A.z i (hpComplexCenter x))) → ok x) →
    (∀ x : Fin d → ℂ, ‖x‖ ≤ 2 → (∀ i, FW.away (periods i) (S i) (4*ε) (A.z i x)) →
      A.manySafe E x ∧ (∀ j, ‖A.manyChart E x j‖ ≤ W) ∧ ‖A.x x‖ ≤ R^v ∧
        ∀ i, ‖A.t i x - (E i).ζ (A.z i x)‖ ≤ R^v) →
    ManyDyadicGeometry (m := m) (k := k) A E periods S ok p v ((R^v)⁻¹) := by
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
  obtain ⟨bad,hbad,hcard,edge,away⟩ := hp_many_lift_rows (J := jetOrder m)
    A periods S T hr rfl mesh hsmall hb size op outside count
  obtain ⟨Ω,hdist,hu,cover⟩ := hp_open_grid hd bad hr₀ hre hr₁ edge
  let X := dyadicBallUnion Ω r r
  have hx (z) (hz : z ∈ X) : ∀ i, FW.away (periods i) (S i) (4*ε) (A.z i z) := by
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

#print axioms hp_many_dyadic_geometry
end Q484.Height
namespace Q484.Height
open Filter Q484.Scales MarkedProjection
open scoped Classical

private theorem hp_many_period_span (P : FW.Periods) (z : ℂ) :
    ∃ a b : ℝ, z = a * P.a + b * P.b := by
  let f : (ℝ × ℝ) →ₗ[ℝ] ℂ :=
    { toFun := fun x => x.1 • P.a + x.2 • P.b
      map_add' := by intro x y; simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_smul' := by intro r x; simp [smul_add, mul_smul] }
  have hi : Function.Injective f := by
    intro x y h
    have he := P.independent (x - y).1 (x - y).2 (by
      have hz : f (x - y) = 0 := by rw [map_sub,h,sub_self]
      simpa [f,Complex.real_smul] using hz)
    exact sub_eq_zero.mp (Prod.ext he.1 he.2)
  have hd : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ ℂ := by
    simp [Module.finrank_prod, Complex.finrank_real_complex]
  obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi z
  exact ⟨x.1,x.2,by simpa [f,Complex.real_smul] using hx.symm⟩

private theorem hp_many_signed_dual {a b a' b' : ℂ} {B : ℝ}
    (u : ℂ →L[ℝ] ℝ) (hu : u a = 1) (hv : u b = 0) (hb : ‖u‖ ≤ B)
    (ha' : a' = a ∨ a' = -a) (hb' : b' = b ∨ b' = -b) :
    ∃ u' : ℂ →L[ℝ] ℝ, u' a' = 1 ∧ u' b' = 0 ∧ ‖u'‖ ≤ B := by
  have hz : u b' = 0 := by rcases hb' with h | h <;> simp [h,hv]
  rcases ha' with h | h
  · exact ⟨u,h ▸ hu,hz,hb⟩
  · exact ⟨-u,by simp [h,hu],by simp [hz],by simpa using hb⟩

set_option maxHeartbeats 2200000
theorem hp_many_geometry_eventually {d : ℕ} {I : Type} [Fintype I]
    {K : I → Type} [∀ i, Fintype (K i)]
    (A : FrameForms K d) (E : I → EllipticChart K)
    (P : I → FW.Periods) (S : I → Finset ℂ)
    (axes : ∀ i, ∃ a b : Fin d, a ≠ b ∧
      (A.z i (Pi.single a 1) = (P i).a ∨ A.z i (Pi.single a 1) = -(P i).a) ∧
      (A.z i (Pi.single b 1) = (P i).b ∨ A.z i (Pi.single b 1) = -(P i).b))
    {p v : ℕ} (hd : 0 < d) (hp : 1 ≤ p) (hv : 154 ≤ v) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → ∀ [NeZero (m^k)],
      ∀ ok : HpGrid d (m^k) → Prop,
      (∀ x, (∀ i, ∀ u ∈ S i, ∀ t, A.z i (hpComplexCenter x) - u ≠ FW.period (P i) t) → ok x) →
      (∀ x : Fin d → ℂ, ‖x‖ ≤ 2 →
        (∀ i, FW.away (P i) (S i) (4*(smoothR m^50)⁻¹) (A.z i x)) →
        A.manySafe E x ∧ (∀ j, ‖A.manyChart E x j‖ ≤ smoothR m^154) ∧
          ‖A.x x‖ ≤ smoothR m^v ∧ ∀ i, ‖A.t i x - (E i).ζ (A.z i x)‖ ≤ smoothR m^v) →
      ManyDyadicGeometry (m := m) (k := k) A E P S ok p v ((smoothR m^v)⁻¹) := by
  choose boxes far using fun i => hpPeriodTruncation A (P i) S
  let T := Finset.univ.biUnion boxes
  have outside (x : Fin d → ℂ) (hx : ‖x‖ ≤ 2) (i : I) (a : ℂ) (ha : a ∈ S i)
      (t : ℤ × ℤ) (ht : t ∉ T) : 4 ≤ ‖A.z i x - a - FW.period (P i) t‖ :=
    far i x hx i a ha t (fun h => ht (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,h⟩))
  choose u w C hu hu' hw hw' positive cu cw using fun i =>
    period_dual_of_span (P i).a (P i).b (hp_many_period_span (P i))
  let B := 1 + ∑ i, C i
  have hb : 0 < B := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg (fun i _ => (positive i).le))
  have bound (i : I) : C i ≤ B :=
    (Finset.single_le_sum (f := C) (fun j _ => (positive j).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  let Z := fun i => (A.z i).toContinuousLinearMap
  filter_upwards [eventually_ge_atTop 1, chartWeight hp hv,
    chartWeight (p := 1) (v := 154) le_rfl le_rfl,
    hp_deleted_eventually d (Fintype.card (HpLift S T)) 1 B 1 one_pos,
    smooth_top.eventually (eventually_ge_atTop (∑ i, ‖Z i‖))] with m hm wt wt' budget hZ
  intro k hk inst ok hok phys
  have hr := budget.1
  have he : 0 < (smoothR m^50)⁻¹ := inv_pos.mpr (pow_pos (smoothR_pos m) _)
  refine hp_many_dyadic_geometry A E P S T ok p v hd (by omega) hb.le wt.1 wt.2.1
    hr ?_ budget.2.1 ?_ outside ?_ ?_ phys
  · apply (inv_le_inv₀ (by positivity) (pow_pos (smoothR_pos m) _)).mpr
    rw [Nat.cast_pow]
    exact (pow_le_pow_right₀ hr (by decide : 50 ≤ 154)).trans
      (wt'.2.1.trans (pow_le_pow_right₀ (by exact_mod_cast hm : (1:ℝ) ≤ m) hk))
  · intro i x
    have h : ‖Z i‖ ≤ ∑ j, ‖Z j‖ :=
      Finset.single_le_sum (f := fun j => ‖Z j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
    exact ((Z i).le_opNorm x).trans (mul_le_mul_of_nonneg_right (h.trans hZ) (norm_nonneg _))
  · intro i a _ t _
    obtain ⟨j,l,hl,hj,hl'⟩ := axes i
    obtain ⟨u',h₁,h₂,c₁⟩ := hp_many_signed_dual (u i) (hu i) (hu' i) ((cu i).trans (bound i)) hj hl'
    obtain ⟨w',h₃,h₄,c₂⟩ := hp_many_signed_dual (w i) (hw' i) (hw i) ((cw i).trans (bound i)) hl' hj
    exact hp_axis_disc (A.z i) j l hl _ _ (a + FW.period (P i) t) rfl rfl
      u' w' h₁ h₂ h₄ h₃ hb.le he.le c₁ c₂
  · intro x hx
    apply hok x
    intro i a ha t h
    have hpos := hx i a ha t
    rw [h, sub_self,norm_zero] at hpos
    linarith
#print axioms hp_many_geometry_eventually
end Q484.Height
