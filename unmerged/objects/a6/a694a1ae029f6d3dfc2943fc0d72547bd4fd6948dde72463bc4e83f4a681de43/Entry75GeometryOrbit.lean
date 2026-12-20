import Q484.JointCrystal.Entry75MarkedOrbit
import Q484.JointCrystal.Entry75DeuringChart
import Q484.JointCrystal.Entry75GeometricDual

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull IsLocalRing
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem entry75GeometryOrbit
    {K : Type} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
    [Algebra.IsAlgebraic ℚ K] (B : ValuationSubring K)
    [DecidableEq (ResidueField B)] (p : ℕ) [Fact p.Prime] [CharP (ResidueField B) p]
    [Algebra (ZMod p) (ResidueField B)]
    (deuring : ∀ (Y : WeierstrassCurve (ResidueField B)) [Y.IsElliptic]
      (a : AddMonoid.End Y.toAffine.Point), TraceRationalMap a → a ≠ 0 →
        entry75DeuringGeometry K p Y a)
    (L : IntermediateField ℚ K) [FiniteDimensional ℚ L]
    (Y : WeierstrassCurve (ResidueField B)) [Y.IsElliptic]
    (β : AddMonoid.End Y.toAffine.Point)
    (rat : TraceRationalMap β)
    (ns : ∀ n : ℤ, ∃ x, β x ≠ n • x)
    [IsAlgClosed (ResidueField B)] [DecidableEq Y.toAffine.FunctionField]
    (atlas : TraceAtlas Y.toAffine)
    (dual : ↥(traceEndRing Y.toAffine) →+ ↥(traceEndRing Y.toAffine))
    (norm : ∀ (a : ↥(traceEndRing Y.toAffine))
      (u : Y.toAffine.FunctionField →ₐ[ResidueField B] Y.toAffine.FunctionField),
      tracePullEval atlas a.val u → ∀ P, (dual a).val (a.val P) = entry75PullDegree Y u • P) :
    ∃ (u w : Y.toAffine.FunctionField →ₐ[ResidueField B] Y.toAffine.FunctionField),
      tracePullEval atlas β u ∧ tracePullEval atlas (1 - β) w ∧
      let d := entry75PullDegree Y u
      let b := entry75PullDegree Y w
    ∃ F : IntermediateField ℚ K, FiniteDimensional ℚ F ∧ L ≤ F ∧ ∃ M : IntermediateField ℚ K, FiniteDimensional ℚ M ∧ F ≤ M ∧
    ∃ (V : WeierstrassCurve (integralPart B.toSubring F))
      (U : Bool × Bool → MvPolynomial Bool (integralPart B.toSubring F))
      (E : WeierstrassCurve K) (D : WeierstrassCurve (ResidueField B))
      (hE : E.IsElliptic) (hD : D.IsElliptic),
      letI := hE
      letI := hD
      ∃ (a : AddMonoid.End E.toAffine.Point)
        (r : E.toAffine.Point →+ D.toAffine.Point) (f : D.toAffine.Point ≃+ Y.toAffine.Point)
        (Q : (Matrix (Fin 2) (Fin 2) M)ˣ),
        let red := f.toAddMonoidHom.comp r
        LiftShortAction E a (Q.val.map M.val) ∧ Function.Surjective red ∧
        (∀ P, red (a P) = β (red P)) ∧
        let j := (integralPart B.toSubring F).subtype
        V.IsElliptic ∧ V.map (B.toSubring.subtype.comp j) = E ∧
        V.map ((residue B).comp j) = D ∧
        represents E (MvPolynomial.map (B.toSubring.subtype.comp j) ∘ U) a ∧
        (∀ n : ℤ, ∃ x, a x ≠ n • x) ∧ Function.Surjective r ∧
        TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) E D r ∧
        linear_marking_over B F f ∧ linear_marking_over B F f.symm ∧
        (∃ v : WeierstrassCurve.VariableChange (integralPart B.toSubring F),
          v.map ((residue B).comp j) • D = Y ∧
          ∀ c d : K, 12*c = E.b₂ → 12*d = (v.map (B.toSubring.subtype.comp j) • E).b₂ →
            traceGauge (-d) * transportVariableMatrix E (v.map (B.toSubring.subtype.comp j)) * traceGauge c =
            !![(B.toSubring.subtype.comp j) v.u,0;0,(B.toSubring.subtype.comp j) (↑v.u⁻¹)]) ∧
        (∀ m : ℕ, ∀ x, f (r ((a ^ m) x)) = (β ^ m) (f (r x))) ∧
        entry75MarkedOutput E a d b := by
  obtain ⟨δ,u,w,_,_,hu,hw,hδ,hsub⟩ :=
    entry75GeometricDual Y atlas (traceEndRing Y.toAffine) dual norm (fun _ => Iff.rfl) β rat ns
  refine ⟨u,w,hu,hw,?_⟩
  refine entry75MarkedOrbit B p ?_ L Y β rat ns δ _ _ hδ hsub
  intro k _ V _ T Z hZ a eq nz graph
  exact entry75DeuringChart p V T (algebraMap k (ResidueField B)) Z a eq graph
    (deuring Z a (rational_of_graph Z a _ graph) nz)

#print axioms entry75GeometryOrbit
end Q484.JointCrystal
