import Q484.CrystalFull.TransportIntegralGlueZero
import Q484.CrystalFull.TransportIntegralGlueAffine
namespace Q484.Crystal
open Q484.CrystalFull MvPolynomial WeierstrassCurve.Affine
variable {O k K : Type*} [CommRing O] [IsDomain O] [Field k] [Field K]
    [DecidableEq K] [Infinite K] [IsAlgClosed K]
    [DecidableEq k] [Infinite k] [IsAlgClosed k]
    {E : WeierstrassCurve K} [E.IsElliptic] [DecidableEq E.toAffine.FunctionField]
    {D : WeierstrassCurve k} [D.IsElliptic]
    [Algebra O K] [IsFractionRing O K]
    [Algebra O E.toAffine.FunctionField] (tower : ∀ b : O, algebraMap O E.toAffine.FunctionField b = algebraMap K E.toAffine.FunctionField (algebraMap O K b))
    (ρ : O →+* k) (sur : Function.Surjective ρ)
    (rank : ∀ a : O, a ≠ 0 → ∀ b : O, ρ b = 0 → ∃ n : ℕ, a ∣ b^n)
    (A : TraceAtlas E.toAffine)
    (a : AddMonoid.End E.toAffine.Point)
    (p : E.toAffine.FunctionField →ₐ[K] E.toAffine.FunctionField)
    (hp : tracePullEval A a p)
    (T : Bool × Bool → MvPolynomial Bool O)
    (g : represents E (MvPolynomial.map (algebraMap O K) ∘ T) a)
    (β : AddMonoid.End D.toAffine.Point) (gb : represents D (MvPolynomial.map ρ ∘ T) β)
    (red : E.toAffine.Point →+ D.toAffine.Point)
    (surj : Function.Surjective red)
    (ar : affineReduction (algebraMap O K) ρ E.toAffine D.toAffine red)
    (compat : ∀ z, red (a z) = β (red z))
    (W : WeierstrassCurve O) (ge : W.map (algebraMap O K) = E) (gd : W.map ρ = D)
    (c : O)
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000
local notation "ι" => algebraMap O K
local notation "F" => E.toAffine.FunctionField
local notation "C₀" => algebraMap K E.toAffine.FunctionField (algebraMap O K c)


include hp g gb surj compat ge gd in
theorem transport_integral_origin_point {R : Subalgebra O F} {v : R →+* k}
    (hc : ∀ b, TransportAt v (algebraMap K F (ι b)) (ρ b))
    (ar' : ∀ z, red z ≠ 0 → ∀ b, TransportAt v
      (algebraMap K F (affineCoords E.toAffine z b))
      (affineCoords D.toAffine (red z) b))
    (X Z : R) (hx : X.val = traceGenericX E.toAffine / (traceGenericY E.toAffine - C₀))
    (hz : Z.val = (traceGenericY E.toAffine - C₀)⁻¹) (h : v Z = 0) :
    ∃ b : R, v b ≠ 0 ∧ b.val * (p (traceGenericX E.toAffine) /
      (p (traceGenericY E.toAffine) - C₀)) ∈ R ∧ b.val * (p (traceGenericY E.toAffine) - C₀)⁻¹ ∈ R := by
  have H := TransportAt.of_mem v X
  have G := TransportAt.of_mem v Z
  rw [hx] at H
  rw [hz,h] at G
  have h₁ : TransportAt v (algebraMap K F E.a₁) D.a₁ := by
    rw [show E.a₁ = ι W.a₁ from congrArg WeierstrassCurve.a₁ ge.symm,
      show D.a₁ = ρ W.a₁ from congrArg WeierstrassCurve.a₁ gd.symm]
    exact hc _
  have h₂ : TransportAt v (algebraMap K F E.a₂) D.a₂ := by
    rw [show E.a₂ = ι W.a₂ from congrArg WeierstrassCurve.a₂ ge.symm,
      show D.a₂ = ρ W.a₂ from congrArg WeierstrassCurve.a₂ gd.symm]
    exact hc _
  have h₃ : TransportAt v (algebraMap K F E.a₃) D.a₃ := by
    rw [show E.a₃ = ι W.a₃ from congrArg WeierstrassCurve.a₃ ge.symm,
      show D.a₃ = ρ W.a₃ from congrArg WeierstrassCurve.a₃ gd.symm]
    exact hc _
  have h₄ : TransportAt v (algebraMap K F E.a₄) D.a₄ := by
    rw [show E.a₄ = ι W.a₄ from congrArg WeierstrassCurve.a₄ ge.symm,
      show D.a₄ = ρ W.a₄ from congrArg WeierstrassCurve.a₄ gd.symm]
    exact hc _
  have h₆ : TransportAt v (algebraMap K F E.a₆) D.a₆ := by
    rw [show E.a₆ = ι W.a₆ from congrArg WeierstrassCurve.a₆ ge.symm,
      show D.a₆ = ρ W.a₆ from congrArg WeierstrassCurve.a₆ gd.symm]
    exact hc _
  obtain ⟨u,w,ou,ow,eq,_⟩ := Q484.Signed.sigma_laurent_long E.toAffine
  obtain ⟨f,fu,fw⟩ := trace_generic_embedding E.toAffine u w
    (trace_transcendental (AlgHom.id K (LaurentSeries K)) u ou) eq
  have he : (E.map (algebraMap K F)).toAffine.Equation
      (traceGenericX E.toAffine) (traceGenericY E.toAffine) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    apply (show Function.Injective f from f.injective)
    simp only [map_add,map_mul,map_pow,fu,fw,WeierstrassCurve.map,AlgHom.commutes]
    exact eq
  have H₀ := TransportAt.origin_zero (W:=E.map (algebraMap K F)) (D:=D)
    (hc c) h₁ h₂ h₃ h₄ h₆ H G he
  have q := transport_vertical_origin_result ι ρ hc A a p hp T g β gb red surj ar'
    compat c H₀ G h₁ h₂ h₃ h₄ h₆
  exact q.1.pair q.2

include tower sur rank hp g gb surj ar compat ge gd in
theorem transport_integral_glue_infinity :
    let x := traceGenericX E.toAffine
    let y := traceGenericY E.toAffine - C₀
    let S := Algebra.adjoin O ({x/y,y⁻¹} : Set F)
    ∃ v : S, (1+v.val*y⁻¹)*(p x/p y) ∈ S ∧ (1+v.val*y⁻¹)*(p y)⁻¹ ∈ S := by
  intro x y S
  let X : S := ⟨x/y,Algebra.subset_adjoin (by simp)⟩
  let Z : S := ⟨y⁻¹,Algebra.subset_adjoin (by simp)⟩
  haveI : Algebra.FiniteType O S := (Subalgebra.fg_iff_finiteType S).mp ⟨{x/y,y⁻¹},by simp [S]⟩
  have py : p y = p (traceGenericY E.toAffine) - C₀ := by
    rw [show y = traceGenericY E.toAffine - C₀ from rfl,map_sub,p.commutes]
  rw [py]
  have h := transport_integral_glue_points S Z (p x/(p (traceGenericY E.toAffine) - C₀))
    (p (traceGenericY E.toAffine) - C₀)⁻¹ 0 0 (K:=K) ρ sur rank
  suffices ∃ b e : S, b+Z*e=1 ∧ b.val*(p x/(p (traceGenericY E.toAffine) - C₀)) ∈ S ∧
      b.val*(p (traceGenericY E.toAffine) - C₀)⁻¹ ∈ S ∧ e.val*0 ∈ S ∧ e.val*0 ∈ S by
    obtain ⟨b,e,hb,hu,hw,_⟩ := this
    refine ⟨-e,?_⟩
    have t : b.val = 1 + (-e:S).val*y⁻¹ := by
      have e' : b.val + y⁻¹*e.val = 1 := congrArg Subtype.val hb
      change b.val = 1 + -e.val*y⁻¹
      linear_combination e'
    rw [← t]
    exact ⟨hu,hw⟩
  apply h
  · intro v hv
    by_cases hz : v Z = 0
    · have hc := transport_integral_at_constant (E:=E) tower ι hv
      exact Or.inl (transport_integral_origin_point ι A a p hp T g a g (AddMonoidHom.id _)
        Function.surjective_id (fun _ => rfl) W ge ge c hc
        (fun z _ b => transport_vertical_generic_constant hc (affineCoords E.toAffine z b))
        X Z rfl rfl hz)
    · exact Or.inr ⟨hz,1,by simp⟩
  · intro v hv
    by_cases hz : v Z = 0
    · have hc := transport_integral_at_constant (E:=E) tower ρ hv
      refine Or.inl (transport_integral_origin_point ρ A a p hp T g β gb red surj compat W ge gd c
        hc ?_ X Z rfl rfl hz)
      intro z hu b
      obtain ⟨f,ef,eg⟩ := ar.1 z hu
      rw [ef,eg]
      exact hc _
    · exact Or.inr ⟨hz,1,by simp⟩
#print axioms transport_integral_glue_infinity
end Q484.Crystal
