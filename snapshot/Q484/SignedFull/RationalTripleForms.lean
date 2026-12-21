import Q484.Signed.SigmaInvariantLogActual
namespace Q484.Signed
open Q484.Crystal WeierstrassCurve.Affine KaehlerDifferential
open scoped Matrix

set_option maxHeartbeats 4000000 in
theorem rational_forms_independent
    {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    [DecidableEq K] [IsAlgClosed K] [IsUltrametricDist K]
    {E : WeierstrassCurve K} [E.IsElliptic] [DecidableEq E.toAffine.FunctionField]
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) :
    let ω := sigmaInvariantForm K (traceGenericX E.toAffine) (traceGenericY E.toAffine)
    LinearIndependent K ![sigmaDifferentialClass ω 1, sigmaDifferentialClass ω (traceGenericX E.toAffine)] := by
  intro ω
  let hsource := Classical.choice (sigma_formal_chart_exists E h1 h3).choose_spec
  let F := sigmaCanonical h1 h3 hsource
  let u := traceGenericX E.toAffine
  let w := traceGenericY E.toAffine
  obtain ⟨ox,ov,eq,ex,ht,chart⟩ := sigmaCanonical_spec h1 h3 hsource
  rw [equation_iff] at eq
  have gen := sigma_function_field_gen E.toAffine
  obtain ⟨δ,hδ,dx,dy⟩ := sigma_kahler_generator E (F 0) u w h1 h3 ox ov eq gen
  have hder (q : E.toAffine.Point) :=
    sigma_chart_derivatives (sigmaLaurentD K) sigmaLaurentD_series E h1 h3
      hsource F u w ox ov eq ex ht (fun a b h => (chart a b h).1) q
  obtain ⟨hD,hR⟩ := sigma_coordinate_dedekind E.toAffine (F 0) u w ox eq
  let R := Algebra.adjoin K ({u,w} : Set E.toAffine.FunctionField)
  letI : IsDedekindDomain R := hR
  letI : IsFractionRing R E.toAffine.FunctionField := sigma_adjoin_fraction gen
  let x₀ : R := ⟨u, Algebra.subset_adjoin (by simp)⟩
  let y₀ : R := ⟨w, Algebra.subset_adjoin (by simp)⟩
  have affine := trace_curve_valuations E.toAffine F R x₀ y₀ rfl eq
    (fun a b h => (chart a b h).2)
  exact sigma_differential_independent E F u w ox ov eq affine ω δ hδ
    (fun q => sigma_chart_coefficients (F q) δ u w E.a₂ E.a₄ gen dx dy
      (hder q).1 (hder q).2)

theorem rational_forms_coefficients {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ω η : V} (hi : LinearIndependent K ![ω,η]) {a b c d : K}
    (he : a • ω + b • η = c • ω + d • η) : a = c ∧ b = d := by
  have h : ∑ i : Fin 2, ![a-c,b-d] i • ![ω,η] i = 0 := by
    rw [Fin.sum_univ_two]
    change (a-c) • ω + (b-d) • η = 0
    rw [sub_smul,sub_smul,sub_add_sub_comm,he,sub_self]
  have hz := Fintype.linearIndependent_iff.mp hi _ h
  exact ⟨sub_eq_zero.mp (hz 0),sub_eq_zero.mp (hz 1)⟩

end Q484.Signed
