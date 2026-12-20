import Q484.CrystalFull.LiftFinal
namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing

theorem lift_power_intertwine {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (a : AddMonoid.End G) (b : AddMonoid.End H) (r : G →+ H)
    (comm : ∀ x, r (a x) = b (r x)) (m : ℕ) (x : G) :
    r ((a ^ m) x) = (b ^ m) (r x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',pow_succ']
    change r (a ((a ^ m) x)) = b ((b ^ m) (r x))
    rw [comm,ih]

set_option maxHeartbeats 3000000 in
theorem simultaneous_marked_powers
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
    ∃ F : IntermediateField ℚ K, FiniteDimensional ℚ F ∧ L ≤ F ∧ ∀ i,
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
        linear_marking_over B F f ∧ linear_marking_over B F f.symm ∧ ∀ m : ℕ, ∀ x, f (r ((a ^ m) x)) = (β i ^ m) (f (r x)) := by
  obtain ⟨F,hF,inc,g⟩ := simultaneous_nonscalar_lifts B p single L Y β rat ns
  refine ⟨F,hF,inc,fun i => ?_⟩
  obtain ⟨V,U,E,D,hE,hD,a,r,f,hV,he,hd,ha,hns,hs,hr,hf,hi,comm⟩ := g i
  letI : E.IsElliptic := hE
  letI : D.IsElliptic := hD
  exact ⟨V,U,E,D,hE,hD,a,r,f,hV,he,hd,ha,hns,hs,hr,hf,hi,
    lift_power_intertwine a (β i) (f.toAddMonoidHom.comp r) comm⟩

#print axioms simultaneous_marked_powers
end Q484.CrystalFull
