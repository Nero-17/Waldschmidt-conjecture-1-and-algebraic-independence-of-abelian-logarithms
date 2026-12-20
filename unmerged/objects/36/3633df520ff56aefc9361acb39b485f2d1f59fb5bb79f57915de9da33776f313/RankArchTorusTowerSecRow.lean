import Q484.HeightFull.RankArchTorusTowerSec
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1800000
variable {K F : Type} [Field K] [Field F]
    {B T U : Over (Spec (CommRingCat.of K))} [GrpObj B] [GrpObj T]
    [IsCommMonObj B] [IsCommMonObj T]
    [Algebra K F] [Algebra K ℂ] [Algebra F ℂ] [IsScalarTower K F ℂ]
local notation "E" => schemePoints B (Over.mk (fieldSpecMap K ℂ))
local notation "G" => schemePoints T (Over.mk (fieldSpecMap K ℂ))
open Q484.Height.IntegralTorus
local notation "H" => schemePoints B (Over.mk (fieldSpecMap K F))
local notation "V" => schemePoints T (Over.mk (fieldSpecMap K F))

open Q484.Height Q484.Height.MarkedUnit Filter Topology
theorem rankArchTorusChartSecRow {A : Type} [AddCommGroup A]
    (D : SigmaExtension A F) (φ : H ≃+ A) (b : H)
    (incl : U ⟶ B) (s : U ⟶ T) (ψ : V →+ D.Point (φ b))
    (sectionF : H → V)
    (compat : ∀ u : Over.mk (fieldSpecMap K F) ⟶ U,
      sectionF (Additive.ofMul (u ≫ incl)) = Additive.ofMul (u ≫ s))
    (cover : ∀ a, φ a ≠ 0 → φ a + φ b ≠ 0 →
      ∃ u : Over.mk (fieldSpecMap K F) ⟶ U, u ≫ incl = a.toMul)
    (read : ∀ a, φ a ≠ 0 → φ a ≠ -φ b → ∀ u : Over.mk (fieldSpecMap K F) ⟶ U,
      u ≫ incl = a.toMul → ψ (Additive.ofMul (u ≫ s)) = D.zeroSection (φ b) (φ a)) :
    ∀ a, φ a ≠ 0 → φ a + φ b ≠ 0 → ψ (sectionF a) = D.zeroSection (φ b) (φ a) := by
  intro a ha hb
  obtain ⟨u,hu⟩ := cover a ha hb
  have eq := compat u
  rw [hu] at eq
  change sectionF a = Additive.ofMul (u ≫ s) at eq
  rw [eq]
  exact read a ha (fun e => hb (by rw [e,neg_add_cancel])) u hu

theorem rankArchTorusTowerSecRow [Infinite H] {A : Type} [AddCommGroup A]
    (D : SigmaExtension A F) (φ : H ≃+ A) (b : H) (π : T ⟶ B) (incl : U ⟶ B) [IsOpenImmersion incl.left]
    (s : U ⟶ T) (hs : s ≫ π = incl)
    (p : V →+ H) (hp : ∀ y, (p y).toMul = y.toMul ≫ π)
    (κ : p.ker ≃+ Additive Fˣ) (bad : Set H) (finite : bad.Finite)


    {S R X Y ζ : ℂ → ℂ} (disc : Q484.HeightGrid.SlopeDisc S R X Y ζ ⊤)
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (log : A → ℂ) (realize : ∀ a b c, algebraMap F ℂ ((D.μ a b c).toMul : F) =
      sigmaMultiply S (log a) (log b) (log c))
    {lattice quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S lattice quasi)
    (fund : ∃ C : Set ℂ, IsCompact C ∧ ∀ w, ∃ z ∈ C, ∃ a, w = z + lattice a)

    (baseMap : A →+ E) (proj : ℂ →+ E) (lift : ∀ a, proj (log a) = baseMap a)
    (nonzero : ∀ a z, proj z = baseMap a → a ≠ 0 → S z ≠ 0)
    (hq : φ b ≠ 0) (avoid : ∀ a, a ∉ bad → φ a ≠ 0 ∧ φ a ≠ -φ b)
    (inc : schemeTorus K Unit ⟶ T)
    (hk : ∀ a, (κ.symm a).val.toMul = unitPoint K F Unit (fun _ => a) ≫ inc)
    (pC : G →+ E) (κC : pC.ker ≃+ Additive ℂˣ)
    (hi : ∀ a, (κC.symm a).val.toMul = unitPoint K ℂ Unit (fun _ => a) ≫ inc)
    (base : ∀ a, baseMap (φ a) = restrictPoints B (fieldTowerArrow K F ℂ) a)
    (per : ∀ a, proj (lattice a) = 0)
    (sec : E → G) (pb : ∀ z, pC (sec (proj z)) = proj z)
    (chart : ∀ u : Over.mk (fieldSpecMap K ℂ) ⟶ U,
      sec (Additive.ofMul (u ≫ incl)) = Additive.ofMul (u ≫ s))
    (r : ℂ → ℂ → G) (pr : ∀ x z, pC (r x z) = proj z)
    (zero : r 0 0 = 0) (atv : ∀ a, a ∉ bad → r (log (φ a)) (log (φ a)) = sec (baseMap (φ a)))
    (smooth : ∀ a, a ∉ bad → ∀ x, AnalyticAt ℂ (fun z =>
      chartRead pC κC (r x z + sec (baseMap (φ a)) - r (x+log (φ a)) (z+log (φ a)))) x)
    (unit : ℂ → ℂ → ℂ) (an : ∀ x, AnalyticAt ℂ (unit x) x) (un : ∀ x, unit x x ≠ 0)
    (axis : unit 0 0 = S (log (φ b)))
    (change : ∀ x, ∀ᶠ z in 𝓝 x, S z ≠ 0 → S (z+log (φ b)) ≠ 0 →
      ∃ l : ℂˣ, sec (proj z) = r x z + chartInclusion pC κC (Additive.ofMul l) ∧
        (l : ℂ) * S (z+log (φ b)) = unit x z * S z) 
    (ψ : V →+ D.Point (φ b)) (kψ : ∀ x : p.ker, ψ x.val = ⟨0,κ x⟩)
    (good : ∀ a ∉ bad, ∃ u : Over.mk (fieldSpecMap K F) ⟶ U, u ≫ incl = a.toMul ∧
      ψ (Additive.ofMul (u ≫ s)) = D.zeroSection (φ b) (φ a))
    (sectionF : H → V)
    (compat : ∀ u : Over.mk (fieldSpecMap K F) ⟶ U,
      sectionF (Additive.ofMul (u ≫ incl)) = Additive.ofMul (u ≫ s))
    (cover : ∀ a, φ a ≠ 0 → φ a + φ b ≠ 0 →
      ∃ u : Over.mk (fieldSpecMap K F) ⟶ U, u ≫ incl = a.toMul) :
    ∀ a, φ a ≠ 0 → φ a + φ b ≠ 0 → ψ (sectionF a) = D.zeroSection (φ b) (φ a) := by
  exact rankArchTorusChartSecRow D φ b incl s ψ sectionF compat cover
    (rankArchTorusTowerSec D (φ b) φ.toAddMonoidHom π incl s hs p hp κ bad finite
      disc simple log realize h fund baseMap proj lift nonzero hq avoid inc hk pC κC hi
      base per sec pb chart r pr zero atv smooth unit an un axis change ψ kψ good)

#print axioms rankArchTorusTowerSecRow
end Q484.HeightFull
