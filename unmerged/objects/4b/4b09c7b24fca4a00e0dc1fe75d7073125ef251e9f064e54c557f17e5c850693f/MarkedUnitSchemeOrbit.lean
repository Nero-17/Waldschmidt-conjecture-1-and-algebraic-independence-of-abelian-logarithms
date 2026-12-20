import Q484.HeightFull.MarkedUnitLiftOrbit
import Q484.HeightFull.MarkedUnitOrbitNatural
import Q484.HeightFull.MarkedUnitOrbitPair
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Height.IntegralTorus
open scoped CategoryTheory.MonObj
namespace Q484.HeightFull
open Q484.Height Q484.Height.MarkedUnit Q484.HeightGrid Q484.Local Q484.AddChange
open scoped Classical
set_option maxHeartbeats 4600000
variable {K C : Type} [Field K] [NumberField K] [Algebra K ℂ] [AddCommGroup C]
    {g₂ g₃ : K}

open Q484.Height.MarkedProjection
open Q484.Crystal
theorem markedSchemeOrbit {I : Type} [LinearOrder I] [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    (height : (markedShort g₂ g₃).Point → ℝ) (cost : ℝ)
    (E : SigmaExtension (markedShort g₂ g₃).Point K)
    (q : ∀ i, J i → (markedShort g₂ g₃).Point) (A₀ : (markedShort g₂ g₃).Point) (hA : addOrderOf A₀ = 0)
    (hq : ∀ i k, q i k ≠ 0) (hr : ∀ i k, markedY (q i k) ≠ 0)
    (G R : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj R] [IsCommMonObj R]
    (T : ∀ i, J i → Over (Spec (.of K))) [∀ i k, GrpObj (T i k)] [∀ i k, IsCommMonObj (T i k)]
    (π : ∀ i k, T i k ⟶ R) [∀ i k, IsMonHom (π i k)]
    (lift : ∀ i k, G ⟶ T i k) [∀ i k, IsMonHom (lift i k)]
    (inc : ∀ i k, schemeTorus K Unit ⟶ T i k)
    (P : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (φ₀ : schemePoints R (Over.mk (𝟙 (Spec (.of K)))) →+ (markedShort g₂ g₃).Point)
    (inj₀ : Function.Injective φ₀)
    (κ₀ : ∀ i k, (markedGroundMap (π i k)).ker ≃+ Additive Kˣ)
    (hi₀ : ∀ i k a, ((κ₀ i k).symm a).val.toMul = unitSections K Unit (fun _ => a) ≫ inc i k)
    (s₀ : ∀ i k, schemePoints R (Over.mk (𝟙 (Spec (.of K)))) →
      schemePoints (T i k) (Over.mk (𝟙 (Spec (.of K)))))
    (hs₀ : ∀ i k a, markedGroundMap (π i k) (s₀ i k a) = a)
    {S A X Y ζ : ℂ → ℂ} (disc : SlopeDisc S A X Y ζ ⊤)
    (embedC : (markedShort g₂ g₃).Point →+ C) (proj : ℂ →+ C)
    {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ quasi)
    (exactness : ∀ z, proj z = 0 ↔ ∃ a, Λ a = z)
    (log : (markedShort g₂ g₃).Point → ℂ) (law : ∀ a, proj (log a) = embedC a)
    (realize : ∀ a b c, algebraMap K ℂ ((E.μ a b c).toMul : K) =
      sigmaMultiply S (log a) (log b) (log c))
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (ode : ∀ v, S v ≠ 0 → deriv Y v = 6 * X v ^ 2 - algebraMap K ℂ g₂ / 2) :
    ∃ bound : ℝ, 0 ≤ bound ∧

      ∀ (F : Type) [Field F] [NumberField F] [Algebra K F] [Algebra F ℂ],
      let σ := algebraMap K F
      let j := markedMapPoint σ g₂ g₃
      let B := (markedShort (σ g₂) (σ g₃)).Point
      ∀ (D : SigmaExtension B F) (embedC' : B →+ C) (log' : B → ℂ),
      (∀ z, algebraMap F ℂ (σ z) = algebraMap K ℂ z) →
      (∀ a, embedC' (j a) = embedC a) → (∀ a, proj (log' a) = embedC' a) →
      (∀ a b c, algebraMap F ℂ ((D.μ a b c).toMul : F) =
        sigmaMultiply S (log' a) (log' b) (log' c)) →
      (∀ a z, proj z = embedC' a → a ≠ 0 → S z ≠ 0) →
      (∀ a z, proj z = embedC' a → a ≠ 0 → algebraMap F ℂ (markedX a) = X z) →
      (∀ a z, proj z = embedC' a → a ≠ 0 → algebraMap F ℂ (markedY a) = Y z) →
      ∀ hF : B → ℝ, (∀ a, hF (j a) = height a) → (∀ x, 0 ≤ hF x) →
        (∀ (n : ℕ) x, hF (n • x) = (n : ℝ)^2 * hF x) →
        (∀ x y, hF (x+y) + hF (x-y) = 2*hF x + 2*hF y) →
        (∀ x, affineHeight (fun _ : Unit => markedX x) ≤ 2*hF x + cost) →
      let U := schemePoints G (Over.mk (fieldSpecMap K F))
      let H := schemePoints R (Over.mk (fieldSpecMap K F))
      let pr := fun i k => mapFieldPoints (L := F) (π i k)
      let lifts := fun i k => mapFieldPoints (L := F) (lift i k)
      ∀ (φ : H →+ B), Function.Injective φ →
      (∀ a, markedX (φ (restrictPoints R (fieldPointArrow K F) a)) = σ (markedX (φ₀ a))) →
      (∀ a, markedY (φ (restrictPoints R (fieldPointArrow K F) a)) = σ (markedY (φ₀ a))) →
      ∀ (r : ∀ i, J i → H)
        (κ : ∀ i k, (pr i k).ker ≃+ Additive Fˣ)
        (s : ∀ i k, H → schemePoints (T i k) (Over.mk (fieldSpecMap K F)))
        (hs : ∀ i k a, pr i k (s i k a) = a)
        (basePt : U → I → H),
      (∀ i k a, ((κ i k).symm a).val.toMul = unitPoint K F Unit (fun _ => a) ≫ inc i k) →
      (∀ i k b, restrictPoints (T i k) (fieldPointArrow K F) (s₀ i k b) =
        s i k (restrictPoints R (fieldPointArrow K F) b)) →
      (∀ i k z, pr i k (lifts i k z) = basePt z i) →
      (∀ i k a b, κ i k ⟨s i k a + s i k b - s i k (a+b), by
        change pr i k _ = 0
        rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ a) (φ b) (φ (r i k))) →
      (∀ i k, φ (r i k) = j (q i k)) →
      ∀ (x : U) (N n : ℕ) [NeZero N] (basis : killedBy N U ≃+ TorsionCoords I N)
        (β : killedBy N H ≃+ ZMod N × ZMod N) (f : Col I (PairIndex I) ≃ Fin n),
      N • x = restrictPoints G (fieldPointArrow K F) P →
      ∀ y : Multiplicative (Fin n → ZMod N),
      let row := hpOrbitInput x basis β f.symm y
      let tor := hpMarkedTor pr κ s hs (fun i k => lifts i k) row.1 row.2.1 row.2.2
      Good (combined (basePt row.2.1) row.2.2) (marks r) →
      ∀ i k, jointEnvelope (fun z => tor i k = z ∨ (tor i k)⁻¹ = z) bound := by
  obtain ⟨b,hb,works⟩ := markedLiftOrbit height cost E q A₀ hA hq hr _ φ₀
    (fun i k => schemePoints (T i k) (Over.mk (𝟙 (Spec (.of K)))))
    (fun i k => markedGroundMap (π i k)) κ₀ s₀ hs₀ (fun i k => markedGroundMap (lift i k) P)
    disc embedC proj h exactness log law realize simple ode
  refine ⟨b,hb,?_⟩
  intro F _ _ _ _ σ j B D embedC' log' comp comm law' realize' nz hp hy
    hF base nonneg scale parallelogram comparison U H pr lifts φ inj hx' hy' r κ s hs basePt
    hi same hl hμ he x N n _ basis β f div
  refine works F D embedC' log' comp comm law' realize' nz hp hy hF base nonneg scale parallelogram
    comparison U H φ inj r (fun i k => schemePoints (T i k) (Over.mk (fieldSpecMap K F)))
    pr κ s hs lifts basePt hl hμ he _ x N n basis β f div
    (restrictPoints R (fieldPointArrow K F)) (fun i k => restrictPoints (T i k) (fieldPointArrow K F))
    (markedOrbitMapNatural φ₀ φ inj₀ inj hx' hy') (fun i k => markedOrbitNatural F (lift i k) P)
    (fun i k => markedOrbitNatural F (π i k)) ?_ (fun i k => same i k _)
  intro i k a
  apply Additive.toMul.injective
  change fieldPointArrow K F ≫ ((κ₀ i k).symm (Additive.ofMul a)).val.toMul = _
  rw [hi₀,← Category.assoc,MarkedProjectionData.hpUnitBaseChange,hi]
  rfl

#print axioms markedSchemeOrbit
end Q484.HeightFull

