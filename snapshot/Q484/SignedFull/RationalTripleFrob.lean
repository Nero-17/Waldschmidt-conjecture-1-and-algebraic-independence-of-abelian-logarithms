import Q484.SignedFull.RationalTripleActual
import Q484.SignedFull.RationalTripleNatural
namespace Q484.Signed
open Q484.Height PowerSeries Filter Topology WeierstrassCurve.Affine Q484.Crystal KaehlerDifferential
open scoped Classical
local instance rationalTripleFrobPrime (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

open Q484.Rank Q484.Curve Module
open scoped TensorProduct Matrix
set_option maxHeartbeats 8000000 in
theorem rational_isogeny_natural
    {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    [DecidableEq K] [IsAlgClosed K] [IsUltrametricDist K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {E E' : WeierstrassCurve K} [E.IsElliptic] [E'.IsElliptic]
    (F : Subfield K) [IsAlgClosed F] (ha : E.a₂ ∈ F) (ha' : E'.a₂ ∈ F)
    (f : E.toAffine.Point →+ E'.toAffine.Point) [Fintype f.ker] [DecidablePred (· ∈ f.ker)]
    [DecidableEq E.toAffine.FunctionField] [DecidableEq E'.toAffine.FunctionField]
    (l : Kˣ)
    (hl : (l : K) ∈ F) (hk : ∀ T : f.ker, T ≠ 0 → sigmaPointX (T : E.toAffine.Point) ∈ F)
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) (h1' : E'.a₁ = 0) (h3' : E'.a₃ = 0)

    (W V : WeierstrassCurve.Affine ℤ)
  [∀ q, TopologicalSpace (bernardiFibre W q)] [∀ q, IsTopologicalAddGroup (bernardiFibre W q)]
  [∀ q, CompactSpace (bernardiFibre W q)] [∀ q, T2Space (bernardiFibre W q)]
  [∀ q, TotallyDisconnectedSpace (bernardiFibre W q)]
  (origin : ∀ q : Nat.Primes, BernardiOrigin W q.val)

    (log : K → K) (hm : ∀ a b, a ≠ 0 → b ≠ 0 → log (a*b) = log a + log b) (hexp : ∀ᶠ u : K in 𝓝 0, log (NormedSpace.exp u) = u)
    {M : Type} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [CompactSpace M] [T2Space M] [TotallyDisconnectedSpace M]
    (loc : (W.map (Int.castRingHom ℚ)).Point →+ M)
    (u : (W.map (Int.castRingHom ℚ)).Point →+ K)
    {N : Type} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [CompactSpace N] [T2Space N] [TotallyDisconnectedSpace N]
    (loc' : (V.map (Int.castRingHom ℚ)).Point →+ N)
    (v : (V.map (Int.castRingHom ℚ)).Point →+ K)
    (hv : Tendsto v (comap loc' (𝓝 0)) (𝓝 0))
    (g : (V.map (Int.castRingHom ℚ)).Point → K)
    (f₀ : (W.map (Int.castRingHom ℚ)).Point →+ (V.map (Int.castRingHom ℚ)).Point)
    (i : (W.map (Int.castRingHom ℚ)).Point →+ E.toAffine.Point)
    (j : (V.map (Int.castRingHom ℚ)).Point →+ E'.toAffine.Point)
    (hi : Function.Injective i)
    (xi : ∀ A, sigmaPointX (i A) = (bernardiX A : K))
    (xj : ∀ A, sigmaPointX (j A) = (bernardiX A : K))
    (comm : ∀ A, f (i A) = j (f₀ A))
    (hu : Tendsto u (comap loc (𝓝 0)) (𝓝 0))
    (h : (W.map (Int.castRingHom ℚ)).Point → K)
    (A : TraceAtlas E.toAffine) (x y : E.toAffine.FunctionField)
    (ev : ∀ᶠ P in cofinite, (A.F P x).coeff 0 = affineCoords E'.toAffine (f P) false ∧
      (A.F P y).coeff 0 = affineCoords E'.toAffine (f P) true)
    (hw : sigmaInvariantForm K x y =
      (l : K) • sigmaInvariantForm K (traceGenericX E.toAffine) (traceGenericY E.toAffine)) :
    let source := (sigma_formal_chart_exists E h1 h3).choose
    let target := (sigma_formal_chart_exists E' h1' h3').choose
    let hsource := Classical.choice (sigma_formal_chart_exists E h1 h3).choose_spec
    let htarget := Classical.choice (sigma_formal_chart_exists E' h1' h3').choose_spec
    let μ := -(sigmaKernelConstant f.ker (l : K) source target / (2*(l : K)))
    BernardiNormalized (bernardiHeight log bernardiX (fun B => bernardiSum source (u B))) h →
    BernardiNormalized (bernardiHeight log bernardiX (fun B => bernardiSum target (v B))) g →
    (∀ᶠ B in comap loc (𝓝 0), B ≠ 0 → u B ≠ 0 ∧ hsource.atPoint (u B) (i B)) →
    (∀ᶠ B in comap loc' (𝓝 0), B ≠ 0 → v B ≠ 0 ∧ htarget.atPoint (v B) (j B)) →
    ∀ (dual : (V.map (Int.castRingHom ℚ)).Point →+ (W.map (Int.castRingHom ℚ)).Point),
    (∀ P, dual (f₀ P) = Fintype.card f.ker • P) →
    (∀ Q, f₀ (dual Q) = Fintype.card f.ker • Q) →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (P : ι → (W.map (Int.castRingHom ℚ)).Point)
      (Q : ι → (V.map (Int.castRingHom ℚ)).Point)
      {U : Submodule ℚ (ℚ ⊗[ℤ] (W.map (Int.castRingHom ℚ)).Point)}
      (b : Basis ι ℚ U) (b' : Basis ι ℚ (U.map (f₀.toIntLinearMap.baseChange ℚ))),
    (∀ i, (b i).val = rationalTensor _ (P i)) →
    (∀ i, (b' i).val = rationalTensor _ (Q i)) →
    let ω := sigmaInvariantForm K (traceGenericX E.toAffine) (traceGenericY E.toAffine)
    let w := sigmaDifferentialClass ω 1
    let t := sigmaDifferentialClass ω (traceGenericX E.toAffine)
    let w' := sigmaDifferentialClass (sigmaInvariantForm K x y) 1
    let t' := sigmaDifferentialClass (sigmaInvariantForm K x y) x
    ∀ {A₀ B C D Ai Bi Ci Di : K}, B ≠ 0 → Bi ≠ 0 →
    ∀ Φ : Module.End K (KaehlerDifferential K E.toAffine.FunctionField ⧸
      LinearMap.range (KaehlerDifferential.D K E.toAffine.FunctionField).toLinearMap),
    Φ w = Ai • w + Bi • t → Φ t = Ci • w + Di • t →
    Φ w' = A₀ • w' + B • t' → Φ t' = C • w' + D • t' →
    (∀ r s : K, t' = s • t + r • w → r = μ ∧ s = (Fintype.card f.ker : K)/(l : K)) ∧
    μ ∈ F ∧ ∀ (a : ℤ) (s : Bool),
      ((Matrix.of (fun i j => cmVeloForm g v (rationalSignedSlope p a A₀ B s) (Q i) (Q j))).det = 0 ↔
       (Matrix.of (fun i j => cmVeloForm h u (rationalSignedSlope p a Ai Bi s) (P i) (P j))).det = 0) := by
  intro source target hsource htarget μ hh hg chart chart' dual df fd ι _ _ P Q U b b' hb hb'
    ω w t w' t' A₀ B C D Ai Bi Ci Di hB hBi Φ fw ft fw' ft'
  have hiω : LinearIndependent K ![w,t] := rational_forms_independent h1 h3
  have hw' : w' = (l : K) • w := by
    dsimp only [w',w,ω,sigmaDifferentialClass]
    rw [hw,one_smul,one_smul,map_smul]
  let ν := (Fintype.card f.ker : K)/(l : K)
  have ht' : t' = ν • t + μ • w :=
    (sigma_isogeny_of_invariant_form p F ha ha' f l hl hk h1 h3 h1' h3' A x y ev hw).2.1
  constructor
  · intro r s hs
    apply rational_forms_coefficients hiω
    rw [add_comm, ← hs, ht', add_comm]
  have hf : !![(l : K),μ;0,ν] * !![A₀,C;B,D] = !![Ai,Ci;Bi,Di] * !![(l : K),μ;0,ν] := by
    apply rational_natural_matrix hiω hw' ht'
    · rw [← fw',hw',map_smul,fw]
    · rw [← ft',ht',map_add,map_smul,map_smul,ft,fw]
  have hc : (l : K) * ν = (Fintype.card f.ker : K) := by
    unfold ν
    exact mul_div_cancel₀ _ l.ne_zero
  exact rational_isogeny_actual p F ha ha' f l hl hk h1 h3 h1' h3' W V origin log hm hexp
    loc u loc' v hv g f₀ i j hi xi xj comm hu h A x y ev hw hh hg chart chart' dual df fd P Q
    b b' hb hb' hc hB hBi hf

end Q484.Signed
