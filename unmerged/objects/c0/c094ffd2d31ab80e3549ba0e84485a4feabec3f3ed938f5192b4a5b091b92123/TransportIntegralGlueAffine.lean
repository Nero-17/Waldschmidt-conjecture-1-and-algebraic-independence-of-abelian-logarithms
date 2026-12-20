import Q484.CrystalFull.TransportIntegralGlue
import Q484.CrystalFull.TransportAvoidKernelGluePoint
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

include tower
theorem transport_integral_at_constant {R : Subalgebra O F} {v : R →+* k}
    (hv : ∀ i, v (algebraMap O R i) = ρ i) (i : O) :
    TransportAt v (algebraMap K F (ι i)) (ρ i) := by
  rw [← tower,← hv]
  exact TransportAt.of_mem v (algebraMap O R i)

include sur rank hp g gb surj ar compat ge gd in
theorem transport_integral_glue_affine
    (avoidK : ∀ P, P ≠ 0 → a P = 0 → affineCoords E.toAffine P true - ι c ≠ 0)
    (avoid : ∀ P, P ≠ 0 → β P = 0 → affineCoords D.toAffine P true - ρ c ≠ 0) :
    let x := traceGenericX E.toAffine
    let y := traceGenericY E.toAffine - C₀
    let R := Algebra.adjoin O ({x,y} : Set F)
    ∃ d e : R, d.val+y*e.val = 1 ∧ d.val*p x ∈ R ∧ d.val*p y ∈ R ∧
      e.val*(p x/p y) ∈ R ∧ e.val*(p y)⁻¹ ∈ R := by
  intro x y R
  let X : R := ⟨x,Algebra.subset_adjoin (by simp)⟩
  let t : R := ⟨y,Algebra.subset_adjoin (by simp)⟩
  let Y := t + algebraMap O R c
  have hy : Y.val = traceGenericY E.toAffine := by
    change traceGenericY E.toAffine - C₀ + algebraMap O F c = _
    rw [tower,sub_add_cancel]
  have py : p y = p (traceGenericY E.toAffine) - C₀ := by
    rw [show y = traceGenericY E.toAffine - C₀ from rfl,map_sub,p.commutes]
  rw [py]
  haveI : Algebra.FiniteType O R := (Subalgebra.fg_iff_finiteType R).mp ⟨{x,y},by simp [R]⟩
  refine transport_integral_glue_points R t (p x) (p (traceGenericY E.toAffine) - C₀) (p x/(p (traceGenericY E.toAffine) - C₀)) (p (traceGenericY E.toAffine) - C₀)⁻¹ (K:=K) ρ sur rank ?_ ?_ |>.imp
    (fun d h => h.imp fun e he => ⟨congrArg Subtype.val he.1,he.2⟩)
  · intro v hv
    have hc := transport_integral_at_constant (E:=E) tower ι hv
    exact transport_vertical_glue_point ι ι hc A a p hp T g a g (AddMonoidHom.id _)
      Function.surjective_id (fun z _ b => transport_vertical_generic_constant hc
        (affineCoords E.toAffine z b)) (fun _ => rfl) W ge ge X Y rfl hy c t rfl avoidK
  · intro v hv
    have hc := transport_integral_at_constant (E:=E) tower ρ hv
    refine transport_vertical_glue_point ι ρ hc A a p hp T g β gb red surj ?_
      compat W ge gd X Y rfl hy c t rfl avoid
    intro z hu b
    obtain ⟨f,ef,eg⟩ := ar.1 z hu
    rw [ef,eg]
    exact hc _
#print axioms transport_integral_glue_affine
end Q484.Crystal
