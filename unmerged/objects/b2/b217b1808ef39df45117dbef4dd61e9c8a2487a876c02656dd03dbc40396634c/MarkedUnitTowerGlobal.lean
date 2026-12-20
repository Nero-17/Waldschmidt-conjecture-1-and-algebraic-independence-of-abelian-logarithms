import Q484.HeightFull.MarkedUnitTowerComparison
import Q484.HeightFull.MarkedUnitOpenGlobal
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
theorem markedTowerGlobal [Infinite H] {A : Type} [AddCommGroup A]
    (D : SigmaExtension A F) (q : A) (φ : H →+ A) (π : T ⟶ B) (incl : U ⟶ B) [IsOpenImmersion incl.left]
    (s : U ⟶ T) (hs : s ≫ π = incl)
    (p : V →+ H) (hp : ∀ y, (p y).toMul = y.toMul ≫ π)
    (κ : p.ker ≃+ Additive Fˣ) (mark : H) (inj : Function.Injective φ) (hm : φ mark = q) (surj : Function.Surjective p)
    (cover : ∀ a, a ∉ ({0,mark,-mark} : Set H) → a.toMul.left (⊥ : PrimeSpectrum F) ∈ Set.range incl.left)

    {S R X Y ζ : ℂ → ℂ} (disc : Q484.HeightGrid.SlopeDisc S R X Y ζ ⊤)
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (log : A → ℂ) (realize : ∀ a b c, algebraMap F ℂ ((D.μ a b c).toMul : F) =
      sigmaMultiply S (log a) (log b) (log c))
    {lattice quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S lattice quasi)
    (fund : ∃ C : Set ℂ, IsCompact C ∧ ∀ w, ∃ z ∈ C, ∃ a, w = z + lattice a)

    (baseMap : A →+ E) (proj : ℂ →+ E) (lift : ∀ a, proj (log a) = baseMap a)
    (nonzero : ∀ a z, proj z = baseMap a → a ≠ 0 → S z ≠ 0)
    (hq : q ≠ 0)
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
    (zero : r 0 0 = 0) (atv : ∀ a, a ∉ ({0,mark,-mark} : Set H) → r (log (φ a)) (log (φ a)) = sec (baseMap (φ a)))
    (smooth : ∀ a, a ∉ ({0,mark,-mark} : Set H) → ∀ x, AnalyticAt ℂ (fun z =>
      chartRead pC κC (r x z + sec (baseMap (φ a)) - r (x+log (φ a)) (z+log (φ a)))) x)
    (unit : ℂ → ℂ → ℂ) (an : ∀ x, AnalyticAt ℂ (unit x) x) (un : ∀ x, unit x x ≠ 0)
    (axis : unit 0 0 = S (log q))
    (change : ∀ x, ∀ᶠ z in 𝓝 x, S z ≠ 0 → S (z+log q) ≠ 0 →
      ∃ l : ℂˣ, sec (proj z) = r x z + chartInclusion pC κC (Additive.ofMul l) ∧
        (l : ℂ) * S (z+log q) = unit x z * S z) :
    ∃ (sT : H → V) (hsT : ∀ a, p (sT a) = a)
      (hμ : ∀ a b, κ ⟨sT a + sT b - sT (a+b), by
        change p _ = 0; rw [map_sub,map_add,hsT,hsT,hsT,sub_self]⟩ = D.μ (φ a) (φ b) q),
      ∀ b, b ≠ 0 → b ≠ mark → b ≠ -mark →
        ∃ u : Over.mk (fieldSpecMap K F) ⟶ U, u ≫ incl = b.toMul ∧ u ≫ s = (sT b).toMul := by
  have avoid := markedRawAvoid_bad q φ ({0,mark,-mark} : Set H) inj mark hm (by simp) (by simp)
  obtain ⟨ψ,prj,ker,good⟩ := markedTowerComparison D q φ π incl s hs p hp κ
    ({0,mark,-mark} : Set H) (by simp) surj cover disc simple log realize h fund baseMap proj lift
    nonzero hq avoid inc hk pC κC hi base per sec pb chart r pr zero atv smooth unit an un axis change
  obtain ⟨sT,hsT,hμ,_,e⟩ := markedOpenGlobal D q φ π incl s hs p hp κ mark surj ψ prj ker good
  exact ⟨sT,hsT,hμ,e⟩

#print axioms markedTowerGlobal
end Q484.HeightFull
