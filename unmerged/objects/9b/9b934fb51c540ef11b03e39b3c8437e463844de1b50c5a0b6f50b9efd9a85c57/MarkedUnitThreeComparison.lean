import Q484.HeightFull.MarkedUnitParameterComparison
import Q484.HeightFull.MarkedUnitThreeTransitions
import Q484.HeightFull.MarkedAffineCharts
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
set_option maxHeartbeats 1800000
variable {K F : Type} [Field K] [Field F]
    {C : AbelianVariety K} {T U : Over (Spec (CommRingCat.of K))} [GrpObj T]
    [IsCommMonObj T]
    [Algebra K F] [Algebra K ℂ] [Algebra F ℂ] [IsScalarTower K F ℂ]
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))
local notation "G" => schemePoints T (Over.mk (fieldSpecMap K ℂ))
open Q484.Height.IntegralTorus
local notation "H" => schemePoints C.variety (Over.mk (fieldSpecMap K F))
local notation "V" => schemePoints T (Over.mk (fieldSpecMap K F))

open Q484.Height Q484.Height.MarkedUnit Filter Topology
theorem markedThreeComparison [Infinite H] {A : Type} [AddCommGroup A]
    (D : SigmaExtension A F) (q : A) (φ : H →+ A) (π : T ⟶ C.variety) [IsMonHom π] (incl : U ⟶ C.variety) [IsOpenImmersion incl.left]
    (s : U ⟶ T) (hs : s ≫ π = incl)
    (p : V →+ H) (hp : ∀ y, (p y).toMul = y.toMul ≫ π)
    (κ : p.ker ≃+ Additive Fˣ) (bad : Set H) (finite : bad.Finite) (surj : Function.Surjective p)
    (cover : ∀ a, a ∉ bad → a.toMul.left (⊥ : PrimeSpectrum F) ∈ Set.range incl.left)

    {S R X Y ζ : ℂ → ℂ} (disc : Q484.HeightGrid.SlopeDisc S R X Y ζ ⊤)
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (log : A → ℂ) (realize : ∀ a b c, algebraMap F ℂ ((D.μ a b c).toMul : F) =
      sigmaMultiply S (log a) (log b) (log c))
    {lattice quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S lattice quasi)
    (fund : ∃ C : Set ℂ, IsCompact C ∧ ∀ w, ∃ z ∈ C, ∃ a, w = z + lattice a)

    (baseMap : A →+ E) (proj : ℂ →+ E) (lift : ∀ a, proj (log a) = baseMap a)
    (nonzero : ∀ a z, proj z = baseMap a → a ≠ 0 → S z ≠ 0)
    (hq : q ≠ 0) (avoid : ∀ a, a ∉ bad → φ a ≠ 0 ∧ φ a ≠ -q)
    (inc : schemeTorus K Unit ⟶ T)
    (hk : ∀ a, (κ.symm a).val.toMul = unitPoint K F Unit (fun _ => a) ≫ inc)
    (pC : G →+ E) (κC : pC.ker ≃+ Additive ℂˣ)
    (hi : ∀ a, (κC.symm a).val.toMul = unitPoint K ℂ Unit (fun _ => a) ≫ inc)
    (base : ∀ a, baseMap (φ a) = restrictPoints C.variety (fieldTowerArrow K F ℂ) a)
    (per : ∀ a, proj (lattice a) = 0)
    (sec : E → G) (pb : ∀ z, pC (sec (proj z)) = proj z)
    (chart : ∀ u : Over.mk (fieldSpecMap K ℂ) ⟶ U,
      sec (Additive.ofMul (u ≫ incl)) = Additive.ofMul (u ≫ s))
    {t₀ : schemeTorus K Unit ⟶ Over.mk (𝟙 (Spec (.of K)))} (sq : IsPullback inc t₀ π 1)
    (zeros : ∀ z, S z = 0 ↔ proj z = 0)
    (t w : E → G) (pt : ∀ a, pC (t a) = a) (pw : ∀ a, pC (w a) = a)
    (norm : t 0 = 0)
    (origin : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∃ l : ℂˣ,
      sec (proj z) = t (proj z) + chartInclusion pC κC (Additive.ofMul l) ∧ (l : ℂ) = -2 * X z / Y z)
    (pole : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∃ l : ℂˣ,
      sec (proj z - proj (log q)) = w (proj z - proj (log q)) + chartInclusion pC κC (Additive.ofMul l) ∧
      (l : ℂ) * (-2 * X z / Y z) = 1)
    (period : ∀ z x, proj x = 0 → S (z+x) ≠ 0 → -2 * X (z+x) / Y (z+x) = -2 * X z / Y z)
    (O : ℂ → C.variety.left.Opens) (hO : ∀ x, IsAffineOpen (O x))
    (a : ∀ x, vectorOpen C (O x) ⟶ T) (ha : ∀ x, a x ≫ π = vectorOpenMap C (O x))
    (charts : ∀ x, ∃ y : ℂ → (Over.mk (fieldSpecMap K ℂ) ⟶ vectorOpen C (O x)),
      (∀ f, AnalyticAt ℂ (fun z => ev (y z) f) x) ∧
      ∀ᶠ z in 𝓝 x, y z ≫ vectorOpenMap C (O x) = (proj z).toMul ∧
        (if proj x = 0 then t (proj z) else if proj x = -proj (log q) then w (proj z)
          else sec (proj z)) = Additive.ofMul (y z ≫ a x)) :
    ∃ ψ : V →+ D.Point q, (∀ y, (ψ y).base = φ (p y)) ∧
      (∀ x : p.ker, ψ x.val = ⟨0,κ x⟩) ∧
      ∀ a ∉ bad, ∃ u : Over.mk (fieldSpecMap K F) ⟶ U, u ≫ incl = a.toMul ∧
        ψ (Additive.ofMul (u ≫ s)) = D.zeroSection q (φ a) := by
  let r := fun x z => if proj x = 0 then t (proj z) else
    if proj x = -proj (log q) then w (proj z) else sec (proj z)
  have pr : ∀ x z, pC (r x z) = proj z := by
    intro x z
    unfold r
    split
    · exact pt _
    split
    · exact pw _
    · exact pb _
  have zero : r 0 0 = 0 := by simp [r,norm]
  have atv : ∀ b, b ∉ bad → r (log (φ b)) (log (φ b)) = sec (baseMap (φ b)) := by
    intro b hb
    have nz := nonzero _ _ (lift _) (avoid b hb).1
    have neg : proj (log (φ b)) ≠ -proj (log q) := by
      intro e
      have hsum : S (log (φ b)+log q) = 0 := (zeros _).mpr (by rw [map_add,e,neg_add_cancel])
      exact nonzero (φ b + q) _ (by rw [map_add,lift,lift,map_add])
        (mt add_eq_zero_iff_eq_neg.mp (avoid b hb).2) hsum
    rw [show r (log (φ b)) (log (φ b)) = sec (proj (log (φ b))) by
      simp only [r,if_neg (mt (zeros _).mpr nz),if_neg neg],lift]
  have smooth := markedUnitAffineComparisonSmooth π inc sq O hO a ha proj φ bad log baseMap sec
    (chartInclusion pC κC) (fun c => Additive.toMul.injective (hi _))
    (chartRead pC κC) (chartRead_inclusion pC κC) r charts atv
  exact markedParameterComparison D q φ π incl s hs p hp κ bad finite surj cover disc simple log
    realize h fund baseMap proj lift nonzero hq avoid inc hk pC κC hi base per sec pb chart
    r pr zero atv smooth (threeTransitions S (fun z => -2 * X z / Y z) (log q) proj zeros
      (nonzero q _ (lift q) hq) (chartInclusion pC κC) sec t w origin pole period)
#print axioms markedThreeComparison
end Q484.HeightFull
