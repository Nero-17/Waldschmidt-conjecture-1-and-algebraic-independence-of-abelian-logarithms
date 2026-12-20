import Q484.CrystalFull.TransportFiniteMarked
import Q484.CrystalFull.JetSectionReceiving
import Q484.CrystalFull.TransportFiniteTangent
import Q484.CrystalFull.JetModelRealTangent
import Q484.CrystalFull.JetModelSeriesChar
import Q484.CrystalFull.JetModelPullCount
namespace Q484.CrystalFull
open IsLocalRing Q484.Crystal Q484.Height WeierstrassCurve Matrix
variable {F K : Type} [NormedField F] [CharZero F] [IsUltrametricDist F] [CompleteSpace F]
    [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 4500000
set_option maxRecDepth 10000
private theorem markNorm (φ : F →+* K) (hφ : Isometry φ) (x : F) : ‖φ x‖ = ‖x‖ := by
  simpa using hφ.dist_eq x 0
noncomputable def markedBallMap (φ : F →+* K) (hφ : Isometry φ) :
    traceTransportBall F →+* traceTransportBall K :=
  (φ.comp (traceTransportBall F).subtype).codRestrict _ (fun z => by
    change ‖φ (z:F)‖ ≤ 1
    rw [markNorm φ hφ]
    exact z.property)
set_option Elab.async false
open scoped Classical in
theorem descendThreeEndN6 (φ : F →+* K) (R : Subring K) [IsLocalRing R] (p : ℕ)
    (c d₀ : Fin 5 → R) (C D : Fin 5 → F) (u : F) (ev : PowerSeries R →+* K)
    (L : Matrix (Fin 2) (Fin 2) (PowerSeries F))
    (h : (((jetModelFive C D).c₄ * Polynomial.C (12:F)⁻¹)^3-27*((jetModelFive C D).c₆ * Polynomial.C (216:F)⁻¹)^2).eval 0 ≠ 0)
    (eqC : φ ∘ C = R.subtype ∘ c) (eqD : φ ∘ D = R.subtype ∘ d₀)
    (ex : ev PowerSeries.X = φ u)
    (es : ∀ s : PowerSeries R, HasSum (fun n : ℕ => R.subtype (PowerSeries.coeff n s) * (φ u)^n) (ev s))
    (mark : TransportMarkedAt φ R p c d₀ C D u ev L h) :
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
    ∀ n : ℕ, 0 < n → ¬ p ∣ n →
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
    ev y = affineCoords E₁.toAffine (jetLabelPoint v₁ T) true ∧ ev d = B₁ T-E₁.a₁/2 ∧
    (fun a => ev (jetLongNumerator a₁ a₃ b₂ x y d a) / 12) =
      jetSectionTriple E₁ (jetLabelPoint v₁ T) (B₁ T) (RingHom.id K) := by
  intro J₀ A B Ω ι E E₀ E₁ J' W π a₁ a₃ b₂ n hn good
  obtain ⟨m,v₀,v₁,B₀,B₁,s₀,s₁,marks⟩ := mark n hn good
  refine ⟨m,v₀,v₁,B₀,B₁,s₀,s₁,?_⟩
  intro T ht nt
  obtain ⟨x,y,d,jet,hx,hy,hd,ex₁,ey₁,ed₁⟩ := marks T ht nt
  refine ⟨x,y,d,jet,hx,hy,hd,ex₁,ey₁,ed₁,?_⟩
  have cv : E₁ = J'.map ev :=
    jetModelLabel_fiber φ R.subtype c d₀ C D eqC eqD (φ u) _ (jetModelSeriesEval R.subtype (φ u) ev ex es)
  have ha : ev a₁ = E₁.a₁ := by rw [cv]; rfl
  have hb : ev a₃ = E₁.a₃ := by rw [cv]; rfl
  have hc : ev b₂ = E₁.b₂ := by rw [cv,map_b₂]; unfold J'; rw [map_b₂]; rfl
  rw [jetLong_specialize,ha,hb,hc,ex₁,ey₁,ed₁,sub_add_cancel]
  rfl

#print axioms descendThreeEndN6
end Q484.CrystalFull
