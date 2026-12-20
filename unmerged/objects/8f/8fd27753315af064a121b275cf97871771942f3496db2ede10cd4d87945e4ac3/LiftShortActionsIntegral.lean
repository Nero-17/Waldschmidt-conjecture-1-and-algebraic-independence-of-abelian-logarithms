import Q484.CrystalFull.LiftShortActionsGL
namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing
set_option maxHeartbeats 3000000 in
theorem simultaneous_short_actions_integral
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
    {I : Type*} [Finite I]
    (L : IntermediateField ℚ K) [FiniteDimensional ℚ L]
    (Y : I → WeierstrassCurve (ResidueField B)) [∀ i, (Y i).IsElliptic]
    (β : ∀ i, AddMonoid.End (Y i).toAffine.Point)
    (rat : ∀ i, TraceRationalMap (β i))
    (ns : ∀ i (n : ℤ), β i ≠ (n : AddMonoid.End (Y i).toAffine.Point)) :
    ∃ F : IntermediateField ℚ K, FiniteDimensional ℚ F ∧ L ≤ F ∧ ∃ M : IntermediateField ℚ K, FiniteDimensional ℚ M ∧ F ≤ M ∧ ∀ i,
    ∃ (V : WeierstrassCurve (integralPart B.toSubring F))
      (U : Bool × Bool → MvPolynomial Bool (integralPart B.toSubring F))
      (hV : V.IsElliptic),
      letI := hD
  obtain ⟨v,hv,hx,mat⟩ := transport_marking_matrix D (Y i) f hf
  letI := hV
      let j := (integralPart B.toSubring F).subtype
      let A₀ : WeierstrassCurve B := V.map j
      let E := A₀.map (algebraMap B K)
      ∃ (D : WeierstrassCurve (ResidueField B)) (hD : D.IsElliptic),
      letI := hD
      ∃ (a : AddMonoid.End E.toAffine.Point)
        (r : E.toAffine.Point →+ D.toAffine.Point) (f : D.toAffine.Point ≃+ (Y i).toAffine.Point)
        (Q : (Matrix (Fin 2) (Fin 2) M)ˣ),
        A₀.map (residue B) = D ∧
        represents E (MvPolynomial.map (B.toSubring.subtype.comp j) ∘ U) a ∧
        (∀ n : ℤ, ∃ x, a x ≠ n • x) ∧ Function.Surjective r ∧
        TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) E D r ∧
        linear_marking_over B F f ∧ linear_marking_over B F f.symm ∧
        (∃ v : WeierstrassCurve.VariableChange (integralPart B.toSubring F),
          v.map ((residue B).comp j) • D = Y i ∧
          (∀ x : D.toAffine.Point, x ≠ 0 →
            affineCoords (Y i).toAffine (f x) false = traceChangeX (v.map ((residue B).comp j)) (affineCoords D.toAffine x false) ∧
            affineCoords (Y i).toAffine (f x) true = traceChangeY (v.map ((residue B).comp j))
              (affineCoords D.toAffine x false) (affineCoords D.toAffine x true)) ∧
          ∀ c d : K, 12*c = E.b₂ → 12*d = (v.map (B.toSubring.subtype.comp j) • E).b₂ →
            traceGauge (-d) * transportVariableMatrix E (v.map (B.toSubring.subtype.comp j)) * traceGauge c =
            !![(B.toSubring.subtype.comp j) v.u,0;0,(B.toSubring.subtype.comp j) (↑v.u⁻¹)]) ∧
        LiftShortAction E a (Q.val.map M.val) ∧
        (∀ m : ℕ, ∀ x, f (r ((a ^ m) x)) = (β i ^ m) (f (r x))) := by
  obtain ⟨F,hF,inc,M,hM,le,g⟩ := simultaneous_short_actions_gl B p single L Y β rat ns
  refine ⟨F,hF,inc,M,hM,le,fun i => ?_⟩
  obtain ⟨V,U,E,D,hE,hD,a,r,f,hV,he,hd,ha,hns,hs,hr,hf,hi,mark,⟨Q,hQ⟩,comm⟩ := g i
  letI := hV
  let j := (integralPart B.toSubring F).subtype
  have he' : (V.map j).map (algebraMap B K) = E :=
    (WeierstrassCurve.map_map _ _ _).trans he
  clear he
  subst E
  exact ⟨V,U,hV,D,hD,a,r,f,Q,(WeierstrassCurve.map_map _ _ _).trans hd,
    ha,hns,hs,hr,hf,hi,⟨v,hv,hx,mat _⟩,hQ,comm⟩
#print axioms simultaneous_short_actions_integral
end Q484.CrystalFull
