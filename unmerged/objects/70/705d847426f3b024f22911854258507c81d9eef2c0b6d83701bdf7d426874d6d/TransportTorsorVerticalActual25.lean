import Q484.CrystalFull.TransportTorsorVeluDen24
import Q484.CrystalFull.TransportTorsorVerticalSelected25
import Q484.CrystalFull.TransportTorsorVerticalPoint25
import Q484.CrystalFull.TransportTorsorVerticalLift25

namespace Q484.Crystal
open Filter Q484.CrystalFull WeierstrassCurve.Affine MvPolynomial
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency true

theorem transport_torsor_vertical_actual25 {O K k : Type*} [CommRing O] [IsDomain O]
    [Field K] [DecidableEq K] [Infinite K] [IsAlgClosed K] [Field k] [IsAlgClosed k]
    [Algebra O K] [IsFractionRing O K]
    {E T : WeierstrassCurve K} [E.IsElliptic] [T.IsElliptic]
    [DecidableEq E.toAffine.FunctionField] [DecidableEq T.toAffine.FunctionField]
    [Algebra O E.toAffine.FunctionField]
    (tower : ∀ d : O, algebraMap O E.toAffine.FunctionField d =
      algebraMap K E.toAffine.FunctionField (algebraMap O K d))
    (A : TraceAtlas E.toAffine) (B : TraceAtlas T.toAffine)
    (φ : E.toAffine.Point →+ T.toAffine.Point) [Finite φ.ker]
    (pull : T.toAffine.FunctionField →ₐ[K] E.toAffine.FunctionField)
    (hp : tracePullEval A φ pull) [Fintype (Multiplicative φ.ker)]
    (degree : letI := pull.toRingHom.toAlgebra;
      Module.finrank T.toAffine.FunctionField E.toAffine.FunctionField = Nat.card φ.ker)
    (num den : Bool → MvPolynomial Bool O)
    (formula : ∀ b, pull (traceFormulaCoords T.toAffine b) =
      aeval (traceFormulaCoords E.toAffine) (MvPolynomial.map (algebraMap O K) (num b)) /
      aeval (traceFormulaCoords E.toAffine) (MvPolynomial.map (algebraMap O K) (den b)))
    (ρ : O →+* k) (sur : Function.Surjective ρ)
    (rank : ∀ d : O, d ≠ 0 → ∀ e : O, ρ e = 0 → ∃ h : ℕ, d ∣ e^h)
    (W V : WeierstrassCurve O) (he : W.map (algebraMap O K) = E)
    (ht : V.map (algebraMap O K) = T)
    (c : O) [DecidableEq k] [Infinite k]
    {D U : WeierstrassCurve k} [D.IsElliptic] [U.IsElliptic]
    (β : D.toAffine.Point →+ U.toAffine.Point)
    (red : E.toAffine.Point →+ D.toAffine.Point)
    (red' : T.toAffine.Point →+ U.toAffine.Point)
    (surj : Function.Surjective red) (compat : ∀ z, red' (φ z) = β (red z))
    (ar : affineReduction (algebraMap O K) ρ E.toAffine D.toAffine red)
    (ar' : affineReduction (algebraMap O K) ρ T.toAffine U.toAffine red')
    (hg : ∀ᶠ q in cofinite,
      ((∀ b, eval (affineCoords D.toAffine q) (MvPolynomial.map ρ (den b)) ≠ 0) ∧
       (∀ b, affineCoords U.toAffine (β q) b =
         eval (affineCoords D.toAffine q) (MvPolynomial.map ρ (num b)) /
         eval (affineCoords D.toAffine q) (MvPolynomial.map ρ (den b)))) ∧
      q ≠ 0 ∧ β q ≠ 0) :
    let x := traceGenericX E.toAffine
    let y := traceGenericY E.toAffine - algebraMap O E.toAffine.FunctionField c
    let p := pull (traceGenericX T.toAffine)
    let q := pull (traceGenericY T.toAffine)
    let S := Algebra.adjoin O ({x/y,y⁻¹} : Set E.toAffine.FunctionField)
    ∃ v : S, (1+v.val*y⁻¹)*(p/q) ∈ S ∧ (1+v.val*y⁻¹)*q⁻¹ ∈ S := by
  have sel := transport_torsor_vertical_selected25 tower A B φ pull hp num den formula
    ρ sur rank W V he ht c 0 β red red' surj compat ar ar' hg
  simp only [map_zero,sub_zero] at sel
  apply sel
  obtain ⟨a,ha⟩ := (Set.finite_range (fun P : φ.ker =>
    (A.F P.val (traceGenericY E.toAffine)).coeff 0)).exists_notMem
  obtain ⟨_,_,_,_,_,_,_,ou,ow⟩ := transport_torsor_velu_den24 A B φ pull hp degree a
    (fun P h e => ha ⟨⟨P,h⟩,e⟩)
  let R := Algebra.adjoin K ({traceGenericX E.toAffine,traceGenericY E.toAffine} :
    Set E.toAffine.FunctionField)
  haveI : IsFractionRing R E.toAffine.FunctionField := trace_generic_fraction E.toAffine
  let P := pull (traceGenericX T.toAffine)
  let Q := pull (traceGenericY T.toAffine)
  obtain ⟨e,ne,he'⟩ := transport_nonzero_pair R (P/Q) Q⁻¹
  have fieldDen := transport_velu_field_infinity24 E (A.F 0)
    (traceGenericX E.toAffine) (traceGenericY E.toAffine) A.ox A.oy
    ((equation_iff ..).mp (trace_generic_nonsingular E.toAffine).1)
    (algebraMap O K c) P Q e.val e.property (fun h => ne (Subtype.ext h))
    he'.1 he'.2 ou ow
  rw [← tower c] at fieldDen
  exact fieldDen

#print axioms transport_torsor_vertical_actual25
end Q484.Crystal
