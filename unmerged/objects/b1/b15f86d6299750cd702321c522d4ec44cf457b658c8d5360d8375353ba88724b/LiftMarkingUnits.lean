import Q484.CrystalFull.LiftMarkingField
namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing Filter Polynomial

theorem restricted_unit {K : Type*} [Field K] [CharZero K]
    (B : ValuationSubring K) (F : IntermediateField ℚ K)
    (x : integralPart B.toSubring F) (h : residue B x.val ≠ 0) : IsUnit x := by
  obtain ⟨u,hu⟩ := (residue_ne_zero_iff_isUnit _).mp h
  have hi : ↑(u⁻¹ : Bˣ) ∈ integralPart B.toSubring F := by
    change B.toSubring.subtype (↑(u⁻¹ : Bˣ)) ∈ F
    have eq : B.toSubring.subtype (↑(u⁻¹ : Bˣ)) = (B.toSubring.subtype x.val)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul,← hu,Units.inv_mul,map_one]
    rw [eq]
    exact F.inv_mem x.property
  let y : integralPart B.toSubring F := ⟨↑(u⁻¹ : Bˣ),hi⟩
  have eq : x * y = 1 := by
    apply Subtype.ext
    change x.val * ↑(u⁻¹ : Bˣ) = 1
    rw [← hu,Units.mul_inv]
  exact ⟨⟨x,y,eq,(mul_comm y x).trans eq⟩,rfl⟩

theorem marking_coeffs_nonzero {k : Type*} [Field k] [DecidableEq k] [IsAlgClosed k]
    {V W : WeierstrassCurve.Affine k} [V.IsElliptic] [W.IsElliptic]
    (e : V.Point ≃+ W.Point) (a b c d t : k)
    (h : ∀ x : V.Point, x ≠ 0 →
      affineCoords W (e x) false = a * affineCoords V x false + b ∧
      affineCoords W (e x) true = c * affineCoords V x true + d * affineCoords V x false + t) :
    a ≠ 0 ∧ c ≠ 0 := by
  haveI : Infinite W.Point := infinite_affine_points W
  have ne (x : W.Point) (hx : x ≠ 0) : e.symm x ≠ 0 :=
    fun hz => hx (e.symm.injective (hz.trans (map_zero _).symm))
  have ha : a ≠ 0 := by
    obtain ⟨x,hx,hn,_⟩ := (trace_no_two_torsion W b).exists
    intro hz
    have eq := (h _ (ne x hx)).1
    rw [e.apply_symm_apply,hz,zero_mul,zero_add] at eq
    exact hn eq
  have hc : c ≠ 0 := by
    intro hz
    let P : k[X] := -(C d * (X - C b) + C (a*t))
    have nz : (C a).map (RingHom.id k) ≠ 0 := by simp [ha]
    obtain ⟨x,hx,hn⟩ := ((show ∀ᶠ x in cofinite, x ∈ affineOpen W from affineOpen_finite W).and
      (planeCode_eventually (RingHom.id k) W P (C a) (.inr nz))).exists
    obtain ⟨h1,h2⟩ := h _ (ne x hx)
    rw [e.apply_symm_apply] at h1 h2
    apply hn
    rw [eval_planeCode]
    simp only [Polynomial.map_id,P,eval_neg,eval_add,eval_mul,eval_sub,eval_C,eval_X,h1,h2,hz]
    ring
  exact ⟨ha,hc⟩

theorem linear_marking_over.units {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {B : ValuationSubring K} [DecidableEq (ResidueField B)] {F : IntermediateField ℚ K}
    {V W : WeierstrassCurve.Affine (ResidueField B)} [V.IsElliptic] [W.IsElliptic]
    {e : V.Point ≃+ W.Point} (h : linear_marking_over B F e) :
    ∃ a b c d t : integralPart B.toSubring F, IsUnit a ∧ IsUnit c ∧
    ∀ x : V.Point, x ≠ 0 →
      affineCoords W (e x) false = residue B a.val * affineCoords V x false + residue B b.val ∧
      affineCoords W (e x) true = residue B c.val * affineCoords V x true +
        residue B d.val * affineCoords V x false + residue B t.val := by
  haveI := trace_residue_closed B
  obtain ⟨a,b,c,d,t,eq⟩ := h
  obtain ⟨ha,hc⟩ := marking_coeffs_nonzero e _ _ _ _ _ eq
  exact ⟨a,b,c,d,t,restricted_unit B F a ha,restricted_unit B F c hc,eq⟩

end Q484.CrystalFull

