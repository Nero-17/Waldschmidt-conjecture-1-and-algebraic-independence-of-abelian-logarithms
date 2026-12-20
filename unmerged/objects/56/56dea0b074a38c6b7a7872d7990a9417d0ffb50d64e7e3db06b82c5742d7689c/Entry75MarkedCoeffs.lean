import Q484.JointCrystal.Entry75MarkedLift
import Q484.JointCrystal.Entry75SpecialCoeffs
import Q484.JointCrystal.Entry75Dual

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull IsLocalRing
set_option maxHeartbeats 3000000 in
theorem entry75MarkedCoeffs
    {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
    [Algebra.IsAlgebraic ℚ K] (B : ValuationSubring K)
    [DecidableEq (ResidueField B)] (p : ℕ) [Fact p.Prime] [CharP (ResidueField B) p]
    [Algebra (ZMod p) (ResidueField B)]
    (single : ∀ (k : IntermediateField (ZMod p) (ResidueField B)), Finite k →
      ∀ (V : WeierstrassCurve k), V.IsElliptic →
      ∀ (T : Bool × Bool → MvPolynomial Bool k)
        (Y : WeierstrassCurve (ResidueField B)) [h : Y.IsElliptic]
        (a : AddMonoid.End Y.toAffine.Point),
        V.map (algebraMap k (ResidueField B)) = Y → a ≠ 0 →
        represents Y (MvPolynomial.map (algebraMap k (ResidueField B)) ∘ T) a →
        AtSomePlace (K := K) p V T)
    (L : IntermediateField ℚ K) [FiniteDimensional ℚ L]
    (Y : WeierstrassCurve (ResidueField B)) [Y.IsElliptic]
    (β : AddMonoid.End Y.toAffine.Point)
    (rat : TraceRationalMap β)
    (ns : ∀ n : ℤ, ∃ x, β x ≠ n • x)
    (δ : AddMonoid.End Y.toAffine.Point) (d b : ℕ) (dual : ∀ P, δ (β P) = d • P)
    (diff : ∀ P, (1 - δ) ((1 - β) P) = b • P) :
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
        ∀ (σ : K →+* ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℚ),
          C.det ≠ 0 → C * (algebraMap ℚ ℂ).mapMatrix X = σ.mapMatrix (Q.val.map M.val) * C →
          (Q.val.map M.val).trace = (((d : ℤ) + 1 - b : ℤ) : K) ∧
          (Q.val.map M.val).det = (d : K) ∧
          ∀ n : ℤ, (Q.val.map M.val - (n : Matrix (Fin 2) (Fin 2) K)).det ≠ 0 := by
  haveI : Nontrivial Y.toAffine.Point := by
    obtain ⟨x,hx⟩ := ns 0
    exact ⟨β x, (0 : ℤ) • x, hx⟩
  obtain ⟨F,hF,inc,M,hM,le,V,U,E,D,hE,hD,a,r,f,Q,lift,surj,comm,
    hV,he,hd,ha,hns,hs,hr,hf,hi,mark,powers⟩ := entry75MarkedLift B p single L Y β rat ns
  letI : E.IsElliptic := hE
  letI : D.IsElliptic := hD
  refine ⟨F,hF,inc,M,hM,le,V,U,E,D,hE,hD,a,r,f,Q,lift,surj,comm,
    hV,he,hd,ha,hns,hs,hr,hf,hi,mark,powers,?_⟩
  intro σ C X hb inter
  exact entry75SpecialCoeffs E a lift β (f.toAddMonoidHom.comp r) surj comm ns _ d
    (entry75Dual β δ d b dual diff) σ C X hb inter

#print axioms entry75MarkedCoeffs
end Q484.JointCrystal
