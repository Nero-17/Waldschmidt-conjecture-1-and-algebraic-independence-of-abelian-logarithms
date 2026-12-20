import Q484.CrystalFull.LiftShort
import Q484.CrystalFull.TransportGraphRealizes
import Q484.CrystalFull.TransportGraphMatrix
namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing
def LiftShortAction {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (E : WeierstrassCurve K) [E.IsElliptic] (a : AddMonoid.End E.toAffine.Point)
    (P : Matrix (Fin 2) (Fin 2) K) : Prop :=
  ∃ (_ : DecidableEq E.toAffine.FunctionField) (A : TraceAtlas E.toAffine)
    (u : E.toAffine.FunctionField →ₐ[K] E.toAffine.FunctionField)
    (G : Module.End K (transportH1 E)),
    tracePullEval A a u ∧ transportCohomRealizes E E u G ∧
    P = traceGauge (-(E.b₂/12)) * transportCohomMatrix E E G * traceGauge (E.b₂/12)

set_option maxHeartbeats 3000000 in
theorem simultaneous_short_actions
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
      (E : WeierstrassCurve K) (D : WeierstrassCurve (ResidueField B))
      (hE : E.IsElliptic) (hD : D.IsElliptic),
      letI := hE
      letI := hD
      ∃ (a : AddMonoid.End E.toAffine.Point)
        (r : E.toAffine.Point →+ D.toAffine.Point) (f : D.toAffine.Point ≃+ (Y i).toAffine.Point),
        let j := (integralPart B.toSubring F).subtype
        V.IsElliptic ∧ V.map (B.toSubring.subtype.comp j) = E ∧
        V.map ((residue B).comp j) = D ∧
        represents E (MvPolynomial.map (B.toSubring.subtype.comp j) ∘ U) a ∧
        (∀ n : ℤ, ∃ x, a x ≠ n • x) ∧ Function.Surjective r ∧
        TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) E D r ∧
        linear_marking_over B F f ∧ linear_marking_over B F f.symm ∧
        (∃ v : WeierstrassCurve.VariableChange (integralPart B.toSubring F),
          v.map ((residue B).comp j) • D = Y i ∧
          ∀ c d : K, 12*c = E.b₂ → 12*d = (v.map (B.toSubring.subtype.comp j) • E).b₂ →
            traceGauge (-d) * transportVariableMatrix E (v.map (B.toSubring.subtype.comp j)) * traceGauge c =
            !![(B.toSubring.subtype.comp j) v.u,0;0,(B.toSubring.subtype.comp j) (↑v.u⁻¹)]) ∧
        (∃ P : Matrix (Fin 2) (Fin 2) K, LiftShortAction E a P ∧ (∀ l t, P l t ∈ M)) ∧
        ∀ m : ℕ, ∀ x, f (r ((a ^ m) x)) = (β i ^ m) (f (r x)) := by

  classical
  obtain ⟨F,hF,inc,g⟩ := simultaneous_short_lifts B p single L Y β rat ns
  choose V U E D hE hD a r f hV he hd ha hns hs hr hf hi mark comm using g
  letI : ∀ i, (E i).IsElliptic := hE
  have acts (i : I) : ∃ P, LiftShortAction (E i) (a i) P := by
    obtain ⟨A⟩ := trace_atlas (E i).toAffine
    obtain ⟨u,G,hu,hG⟩ := transport_graph_generic (E i) A (a i) _ (ha i)
    exact ⟨_,inferInstance,A,u,G,hu,hG,rfl⟩
  choose P hP using acts
  let z := fun b : I × Fin 2 × Fin 2 => P b.1 b.2.1 b.2.2
  let M := IntermediateField.adjoin ℚ (Set.range z)
  haveI : FiniteDimensional ℚ M := by
    apply IntermediateField.finiteDimensional_adjoin
    intro x _
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral
  letI : FiniteDimensional ℚ F := hF
  refine ⟨F,hF,inc,F ⊔ M,IntermediateField.finiteDimensional_sup _ _,le_sup_left,fun i => ?_⟩
  exact ⟨V i,U i,E i,D i,hE i,hD i,a i,r i,f i,hV i,he i,hd i,ha i,hns i,hs i,hr i,hf i,hi i,
    mark i,⟨P i,hP i,fun l t => (show M ≤ F ⊔ M from le_sup_right)
      (IntermediateField.subset_adjoin ℚ _ ⟨(i,l,t),rfl⟩)⟩,comm i⟩
#print axioms simultaneous_short_actions
end Q484.CrystalFull
