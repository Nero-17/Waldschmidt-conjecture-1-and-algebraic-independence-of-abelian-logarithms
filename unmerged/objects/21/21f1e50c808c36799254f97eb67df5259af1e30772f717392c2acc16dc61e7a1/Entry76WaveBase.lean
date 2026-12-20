import Q484.JointCrystal.Entry75SchemeCoeffs
import Q484.JointCrystal.Entry75WaveWindow

namespace Q484.Katz
open Q484.Crystal Q484.CrystalFull Q484.JointCrystal IsLocalRing
set_option maxHeartbeats 3600000
set_option maxRecDepth 8500
set_option backward.isDefEq.respectTransparency false

variable {L : Type} [Field L] [CharZero L] [DecidableEq L] [IsAlgClosed L] [Algebra.IsAlgebraic ℚ L]
    {T₀ : Type} [NormedField T₀] [CharZero T₀] [Algebra L T₀] [IsScalarTower ℚ L T₀] [IsAlgClosed T₀]

/-- The graph, pullback and cohomology refer to a single lift.  No window
statement or comparison with a complex period matrix is assumed. -/
def Entry76WaveBase (E : WeierstrassCurve L) [E.IsElliptic] (α : AddMonoid.End E.toAffine.Point)
    (cohom : Module.End L (transportH1 E)) (d b : ℕ) (A : Matrix (Fin 2) (Fin 2) L)
    (prime : ℕ) [Fact prime.Prime] (Bp : Matrix (Fin 2) (Fin 2) T₀) : Prop :=
  Bp.det = 1 ∧
  (∃ U : Bool × Bool → MvPolynomial Bool L, represents E U α) ∧
  (∃ (_ : DecidableEq E.toAffine.FunctionField) (atlas : TraceAtlas E.toAffine)
    (pull : E.toAffine.FunctionField →ₐ[L] E.toAffine.FunctionField),
    tracePullEval atlas α pull ∧ transportCohomRealizes E E pull cohom ∧
    A = traceGauge (-(E.b₂/12)) * transportCohomMatrix E E cohom * traceGauge (E.b₂/12)) ∧
  ∃ (k : Type) (_ : Field k) (_ : CharP k prime) (_ : DecidableEq k)
    (Y : WeierstrassCurve k) (_ : Y.IsElliptic)
    (β δ : AddMonoid.End Y.toAffine.Point) (red : E.toAffine.Point →+ Y.toAffine.Point),
    Function.Surjective red ∧ (∀ x, red (α x) = β (red x)) ∧
    (∀ n : ℤ, ∃ x, β x ≠ n • x) ∧ (∀ x, δ (β x) = d • x) ∧
    ∀ x, (1-δ) ((1-β) x) = b • x

theorem Entry76WaveBase.short {E : WeierstrassCurve L} [E.IsElliptic]
    {α : AddMonoid.End E.toAffine.Point} {cohom : Module.End L (transportH1 E)}
    {d b : ℕ} {A : Matrix (Fin 2) (Fin 2) L} {prime : ℕ} [Fact prime.Prime]
    {Bp : Matrix (Fin 2) (Fin 2) T₀} (h : Entry76WaveBase E α cohom d b A prime Bp) :
    A = traceGauge (-(E.b₂/12)) * transportCohomMatrix E E cohom * traceGauge (E.b₂/12) := by
  obtain ⟨_,_,⟨_,_,_,_,_,eq⟩,_⟩ := h
  exact eq

theorem Entry76WaveBase.nonScalar {E : WeierstrassCurve L} [E.IsElliptic]
    {α : AddMonoid.End E.toAffine.Point} {cohom : Module.End L (transportH1 E)}
    {d b : ℕ} {A : Matrix (Fin 2) (Fin 2) L} {prime : ℕ} [Fact prime.Prime]
    {Bp : Matrix (Fin 2) (Fin 2) T₀} (h : Entry76WaveBase E α cohom d b A prime Bp) :
    ∀ n : ℤ, ∃ x, α x ≠ n • x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,β,_,red,surj,comm,ns,_,_⟩ := h
  intro n
  obtain ⟨x,hx⟩ := ns n
  obtain ⟨y,rfl⟩ := surj x
  refine ⟨y,fun he => hx ?_⟩
  rw [← comm,he,map_zsmul]

#print axioms Entry76WaveBase.short
#print axioms Entry76WaveBase.nonScalar
theorem Entry76WaveBase.wave {E : WeierstrassCurve L} [E.IsElliptic]
    {α : AddMonoid.End E.toAffine.Point} {cohom : Module.End L (transportH1 E)}
    {d b : ℕ} {A : Matrix (Fin 2) (Fin 2) L} {prime : ℕ} [Fact prime.Prime]
    {Bp : Matrix (Fin 2) (Fin 2) T₀} (h : Entry76WaveBase E α cohom d b A prime Bp) :
    entry75WaveWindow E α cohom d b A prime Bp := by
  obtain ⟨det,⟨U,graph⟩,⟨dec,atlas,pull,ev,act,eq⟩,k,_,_,_,Y,_,β,δ,red,surj,comm,ns,dual,diff⟩ := h
  haveI : Nontrivial Y.toAffine.Point := by
    obtain ⟨x,hx⟩ := ns 0
    exact ⟨β x, (0 : ℤ) • x, hx⟩
  letI := dec
  have lift : LiftShortAction E α A := ⟨dec,atlas,pull,cohom,ev,act,eq⟩
  have coeffs := entry75SpecialCoeffs E α lift β red surj comm ns _ d (entry75Dual β δ d b dual diff)
  unfold entry75WaveWindow
  intro I K _ _ _ _ _ _ _ _ W W₀ _ href _ _ reference moving
  refine entry75WaveWindowOfActual E α cohom d b A prime Bp det ?_ W W₀ href reference moving
  unfold entry75ActualWindow
  intro I₂ K₂ _ _ _ _ _ _ _ _ W₂ W₃ _ href₂ _ _ reference₂ moving₂
  exact
    (entry75ActualWindowOfCoeffs E α cohom d b A prime lift
      (fun σ C X hb inter => coeffs σ C X hb inter) U graph atlas pull ev act) W₂ W₃ href₂ reference₂ moving₂

#print axioms Entry76WaveBase.wave
theorem entry76WaveBaseOfScheme
    {K : Type} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
    [Algebra.IsAlgebraic ℚ K] (B : ValuationSubring K)
    [DecidableEq (ResidueField B)] (p : ℕ) [Fact p.Prime] [CharP (ResidueField B) p]
    [Algebra (ZMod p) (ResidueField B)]
    (deuring : ∀ (Y : WeierstrassCurve (ResidueField B)) [Y.IsElliptic]
      (a : AddMonoid.End Y.toAffine.Point), TraceRationalMap a → a ≠ 0 →
        entry75DeuringScheme K p Y a)
    (L : IntermediateField ℚ K) [FiniteDimensional ℚ L]
    (Y : WeierstrassCurve (ResidueField B)) [Y.IsElliptic]
    (β : AddMonoid.End Y.toAffine.Point)
    (rat : TraceRationalMap β)
    (ns : ∀ n : ℤ, ∃ x, β x ≠ n • x)
    [IsAlgClosed (ResidueField B)] [DecidableEq Y.toAffine.FunctionField]
    (atlas : TraceAtlas Y.toAffine)
    (dual : ↥(traceEndRing Y.toAffine) →+ ↥(traceEndRing Y.toAffine))
    (norm : Entry75DualLaw Y atlas dual) :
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
        entry75MarkedOutput E a d b ∧
        ∃ (_ : DecidableEq E.toAffine.FunctionField) (chart : TraceAtlas E.toAffine)
          (pull : E.toAffine.FunctionField →ₐ[K] E.toAffine.FunctionField)
          (cohom : Module.End K (transportH1 E)),
          tracePullEval chart a pull ∧ transportCohomRealizes E E pull cohom ∧
          ∀ {T : Type} [NormedField T] [CharZero T] [Algebra K T] [IsScalarTower ℚ K T] [IsAlgClosed T]
            (Bp : Matrix (Fin 2) (Fin 2) T), Bp.det = 1 →
            Entry76WaveBase E a cohom d b (Q.val.map M.val) p Bp := by
  haveI : Nontrivial Y.toAffine.Point := by
    obtain ⟨x,hx⟩ := ns 0
    exact ⟨β x, (0 : ℤ) • x, hx⟩
  obtain ⟨u,w,hu,hw,F,hF,inc,M,hM,le,V,U,E,D,hE,hD,a,r,f,Q,lift,surj,comm,
    hV,he,hd,ha,hns,hs,hr,hf,hi,mark,powers,out⟩ :=
    entry75SchemeOrbit B p deuring L Y β rat ns atlas dual norm
  letI : E.IsElliptic := hE
  letI : D.IsElliptic := hD
  obtain ⟨δ,_,_,hδ,hsub⟩ := entry75GeometricDualOfPull Y atlas dual norm β u w hu hw _ _ rfl rfl
  refine ⟨u,w,hu,hw,F,hF,inc,M,hM,le,V,U,E,D,hE,hD,a,r,f,Q,lift,surj,comm,
    hV,he,hd,ha,hns,hs,hr,hf,hi,mark,powers,out,?_⟩
  obtain ⟨dec,chart,pull,cohom,ev,act,eq⟩ := lift
  letI := dec
  refine ⟨dec,chart,pull,cohom,ev,act,?_⟩
  intro T _ _ _ _ _ Bp det
  exact ⟨det,⟨_,ha⟩,⟨dec,chart,pull,ev,act,eq⟩,ResidueField B,inferInstance,inferInstance,
    inferInstance,Y,inferInstance,β,δ,f.toAddMonoidHom.comp r,surj,comm,ns,hδ,hsub⟩

#print axioms entry76WaveBaseOfScheme
end Q484.Katz
