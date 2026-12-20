import Q484.JointCrystal.Entry75OrbitReference
import Q484.JointCrystal.Entry75MarkedLift

namespace Q484.JointCrystal
open NumberField Module Q484.Crystal Q484.CrystalFull IsLocalRing Q484.Height Q484.Criterion Q484.Readout
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

def entry75MarkedOutput {F : Type} [Field F] [CharZero F] [DecidableEq F]
    (E : WeierstrassCurve F) [E.IsElliptic] (α : AddMonoid.End E.toAffine.Point)
    (d b : ℕ) : Prop :=
  ∀ {I K : Type} [LinearOrder I] [Fintype I] [Finite (PairIndex I)]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    [Field K] [CharZero K] [Algebra F K] [IsScalarTower ℚ F K] [IsAlgClosed K]
    {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {r : Basis (Fin 2) K M} {s : Basis (Fin 2) K N} {e : M ≃ₗ[K] N}
    {f : M →ₗ[K] M} {v : N →ₗ[K] N}
    (Bp : Matrix (Fin 2) (Fin 2) K) (bp : Bp = (LinearMap.toMatrix r s e.toLinearMap).transpose)
    (ι : transportH1 E →ₛₗ[algebraMap F K] M)
    (h₀ : r 0 = ι ((traceTransportBasis E.toAffine).equiv (1,0)))
    (h₁ : r 1 = ι ((traceTransportBasis E.toAffine).equiv (-(E.b₂/12),1)))
    (base : ∀ [DecidableEq E.toAffine.FunctionField] (atlas : TraceAtlas E.toAffine)
      (pull : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
      (G : Module.End F (transportH1 E)), tracePullEval atlas α pull →
      transportCohomRealizes E E pull G → ∀ x, f (ι x) = ι (G x)) (comm : ∀ x, v (e x) = e (f x))
    (cup : N →ₗ[K] N →ₗ[K] K) (alt : ∀ x, cup x x = 0)
    (hs : cup (s 0) (s 1) = 1) (hr : cup (e (r 0)) (e (r 1)) = 1)
    {C₀ : Type} [AddCommGroup C₀] [Module ℚ C₀] (basis : Basis (Fin 2) ℚ C₀)
    (period : transportH1 E → C₀ →ₗ[ℚ] ℂ) (σ : F →+* ℂ)
    (u : Module.End ℚ C₀)
    (add : ∀ v w, period (v + w) = period v + period w)
    (scal : ∀ (a : F) v c, period (a • v) c = σ a * period v c)
    (natural : ∀ [DecidableEq E.toAffine.FunctionField] (atlas : TraceAtlas E.toAffine)
      (pull : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
      (G : Module.End F (transportH1 E)), tracePullEval atlas α pull →
      transportCohomRealizes E E pull G → ∀ v c, period (G v) c = period v (u c))
    (regular : (entry75Periods E basis period).det ≠ 0)
    (s' : Basis (Fin 2) K N)
    (alg : ∀ i j, LinearMap.toMatrix s' s (LinearMap.id : N →ₗ[K] N) i j ∈ Set.range (algebraMap F K))
    (a : ℤ) (ha : a ≠ 0) (l : I → Fin 2 → K) (g : PairIndex I → K)
    {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ)
    {Base : Type} [Field Base] [NumberField Base]
    (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (e₀ : ℤ) (U D : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I (PairIndex I) → ℂ) (hu : U.det ≠ 0) (hd : D.det = 1)
    (data : CurvePhysicalInput prime place e₀ (scaledMarks (a : K) l g)
      Bp U D m),
    entry75SumStatement F (LinearMap.toMatrix s' s' v).transpose ((((d:ℤ)+1-b):ℤ):F) (d:F) (originalMarks l g) ∧
    entry75PlainStatement F (LinearMap.toMatrix s' s' v).transpose ((((d:ℤ)+1-b):ℤ):F) (d:F)

theorem entry75MarkedOrbit
    {K : Type} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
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
        entry75MarkedOutput E a d b := by
  haveI : Nontrivial Y.toAffine.Point := by
    obtain ⟨x,hx⟩ := ns 0
    exact ⟨β x, (0 : ℤ) • x, hx⟩
  obtain ⟨F,hF,inc,M,hM,le,V,U,E,D,hE,hD,a,r,f,Q,lift,surj,comm,
    hV,he,hd,ha,hns,hs,hr,hf,hi,mark,powers⟩ := entry75MarkedLift B p single L Y β rat ns
  letI : E.IsElliptic := hE
  letI : D.IsElliptic := hD
  refine ⟨F,hF,inc,M,hM,le,V,U,E,D,hE,hD,a,r,f,Q,lift,surj,comm,
    hV,he,hd,ha,hns,hs,hr,hf,hi,mark,powers,?_⟩
  intro I Ω _ _ _ _ _ _ _ _ _ _ R N _ _ _ _ r₀ s₀ e₀ f₀ v₀ Bp bp ι h₀ h₁ base
    compat cup alt pair ref C₀ _ _ basis period σ u add scal natural regular s' alg z hz
    l g Γ planes Base _ _ prime _ place _ _ exponent U₀ D₀ m hu hd₀ data
  exact entry75OrbitReference (r:=r₀) (s:=s₀) (e:=e₀) (f:=f₀) (v:=v₀)
    Bp bp E a lift ι h₀ h₁ base compat cup alt pair ref β (f.toAddMonoidHom.comp r)
    surj comm ns δ d b dual diff basis period σ u add scal natural regular s' alg z hz
    l g planes prime place exponent U₀ D₀ m hu hd₀ data

#print axioms entry75MarkedOrbit
end Q484.JointCrystal
