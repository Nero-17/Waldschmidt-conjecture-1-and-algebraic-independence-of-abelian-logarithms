import Q484.CrystalFull.JetModelRealMark
import Q484.CrystalFull.TransportLineEmbedding
import Q484.Crystal.TraceResidueMap
namespace Q484.CrystalFull
open IsLocalRing Q484.Crystal Q484.Height WeierstrassCurve MvPowerSeries Matrix
variable {σ I : Type*} {K F : Type} [NormedField F] [CharZero F] [NormedField K] [CharZero K]
    [Fintype σ] [Fintype I] [IsUltrametricDist K] [CompleteSpace K]
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 5000000 in
open scoped Classical in
theorem jetModelRealTangent [IsAlgClosed K] (φ : F →+* K) (R : Subring K) [IsLocalRing R]
    [HenselianRing R (maximalIdeal R)] (ℓ : ℕ) [CharP (ResidueField (PowerSeries R)) ℓ]
    (mem : ∀ a : K, a ∈ R ↔ ‖a‖ ≤ 1)
    (hp : ℓ.Prime) (c d₀ : Fin 5 → R) (C D : Fin 5 → F)
    (eqC : φ ∘ C = R.subtype ∘ c) (eqD : φ ∘ D = R.subtype ∘ d₀)
    [((jetModelFive c d₀).map (Polynomial.evalRingHom 0)).IsElliptic]
    (count : ∀ d : ℕ, ¬ ℓ ∣ d → Nat.card {T :
      ((jetModelFive C D).map ((Polynomial.evalRingHom 0).comp (Polynomial.mapRingHom φ))).toAffine.Point //
        d • T = 0} = d^2)
    (u : F) (hu : ‖φ u‖ < 1) (ev : PowerSeries R →+* K) (ex : ev PowerSeries.X = φ u)
    (es : ∀ s : PowerSeries R, HasSum (fun n : ℕ => R.subtype (PowerSeries.coeff n s) * (φ u)^n) (ev s))
    (n : ℕ) (hn : 0 < n) (prime : ¬ ℓ ∣ n) :
    let J₀ := jetModelFive c d₀
    let A := (jetModelFive C D).c₄ * Polynomial.C (12:F)⁻¹
    let B := (jetModelFive C D).c₆ * Polynomial.C (216:F)⁻¹
    let Ω := FractionRing (PowerSeries K)
    let ι := jetModelFracι K
    let E := (jetModelFive C D).map
      ((Polynomial.aeval (ι PowerSeries.X) : Polynomial K →ₐ[K] Ω).toRingHom.comp (Polynomial.mapRingHom φ))
    let E₀ := (jetModelFive C D).map ((Polynomial.evalRingHom 0).comp (Polynomial.mapRingHom φ))
    let E₁ := (jetModelFive C D).map ((Polynomial.evalRingHom (φ u)).comp (Polynomial.mapRingHom φ))
    let J' := J₀.map (Polynomial.aeval (PowerSeries.X : PowerSeries R) : Polynomial R →ₐ[R] PowerSeries R).toRingHom
    let W := J'.map (residue (PowerSeries R))
    let π := (residue (PowerSeries R)).comp (PowerSeries.C : R →+* PowerSeries R)
    let a₁ := Polynomial.aeval (PowerSeries.X : PowerSeries R) J₀.a₁
    let a₃ := Polynomial.aeval (PowerSeries.X : PowerSeries R) J₀.a₃
    let b₂ := Polynomial.aeval (PowerSeries.X : PowerSeries R) J₀.b₂
    ∀ h : (A^3-27*B^2).eval 0 ≠ 0,
    ∀ L : Matrix (Fin 2) (Fin 2) (PowerSeries F),
    let r := jetStandardBase (σ:=Unit) (RingHom.id F) A B h
    L.map PowerSeries.derivative = !![r.α,r.β;-r.k,-r.α] * L →
    ∃ (m : ℕ) (v₀ : killedBy n E₀.toAffine.Point ≃+ killedBy n W.toAffine.Point)
      (v₁ : killedBy n E₁.toAffine.Point ≃+ killedBy n W.toAffine.Point)
      (B₀ B₁ : W.toAffine.Point → K),
    JetModelSlopeLaw W E₀ v₀ B₀ ∧ JetModelSlopeLaw W E₁ v₁ B₁ ∧
    ∀ T : W.toAffine.Point, n • T = 0 → T ≠ 0 →
    ∃ x y d : PowerSeries R,
    (let z := jetLongNumerator a₁ a₃ b₂ x y d
     let a := jetStandardBase (σ:=Unit) φ A B h
     let X := jetLongSeries R.subtype (z 0)
     let Y := jetLongSeries R.subtype (z 1)
     let b := jetLongSeries R.subtype (z 2)
     let H := 6*X^2-a.c
     let J := !![Y,0; H,0; X,1]
     let D' := !![-4*a.β*X-2*a.α, a.β*b, a.β*Y;
       12*a.β*X*b-3*a.β*Y, -3*a.α-3*a.β*X, a.β*H; a.β*b, -a.l, a.β*X-a.α]
     let M := L.map (PowerSeries.map φ)
     Nonempty (JetMarkedSection K Ω (killedBy (n*m) W.toAffine.Point) X Y b a.c a.B a.α a.β) ∧
       (J * M).map PowerSeries.derivative = D' * (J * M)) ∧
    R.subtype (PowerSeries.constantCoeff x) = affineCoords E₀.toAffine (jetLabelPoint v₀ T) false ∧
    R.subtype (PowerSeries.constantCoeff y) = affineCoords E₀.toAffine (jetLabelPoint v₀ T) true ∧
    R.subtype (PowerSeries.constantCoeff d) = B₀ T-E₀.a₁/2 ∧
    ev x = affineCoords E₁.toAffine (jetLabelPoint v₁ T) false ∧
    ev y = affineCoords E₁.toAffine (jetLabelPoint v₁ T) true ∧ ev d = B₁ T-E₁.a₁/2 := by
  intro J₀ A B Ω ι E E₀ E₁ J' W π a₁ a₃ b₂ h
  intro L r flow
  letI := jetModelFrac_charZero K
  obtain ⟨m,v₀,v₁,B₀,B₁,hs,ht,all⟩ := jetModelRealMark (σ:=Unit)
    φ R ℓ mem hp c d₀ C D eqC eqD count u hu ev ex es n hn prime h
  refine ⟨m,v₀,v₁,B₀,B₁,hs,ht,?_⟩
  intro T killed nz
  obtain ⟨x,y,d,⟨q⟩,coords⟩ := all T killed nz
  let a := jetStandardBase (σ:=Unit) φ A B h
  exact ⟨x,y,d,⟨⟨q⟩,q.tangent a.hk a.hl _ (jetStandardFlow_embedding φ A B h L flow)⟩,coords⟩
#print axioms jetModelRealTangent
end Q484.CrystalFull
