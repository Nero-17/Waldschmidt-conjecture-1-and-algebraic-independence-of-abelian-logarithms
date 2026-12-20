import Q484.HeightFull.MarkedUnitThreeComparison
import Q484.HeightFull.MarkedUnitOpenOrigin
import Q484.HeightFull.MarkedUnitOpenGlobal
import Q484.HeightFull.MarkedUnitOpenSurj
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
theorem markedThreeFull [Infinite H] {A : Type} [AddCommGroup A]
    (D : SigmaExtension A F) (q : A) (φ : H →+ A) (π : T ⟶ C.variety) [IsMonHom π] (incl : U ⟶ C.variety) [IsOpenImmersion incl.left]
    (s : U ⟶ T) (hs : s ≫ π = incl)
    (p : V →+ H) (hp : ∀ y, (p y).toMul = y.toMul ≫ π)
    (κ : p.ker ≃+ Additive Fˣ) (mark : H) (inj : Function.Injective φ) (hm : φ mark = q)
    (cover : ∀ a, a ∉ ({0,-mark} : Set H) → a.toMul.left (⊥ : PrimeSpectrum F) ∈ Set.range incl.left)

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
    (base : ∀ a, baseMap (φ a) = restrictPoints C.variety (fieldTowerArrow K F ℂ) a)
    (per : ∀ a, proj (lattice a) = 0)
    (sec : E → G) (pb : ∀ z, pC (sec (proj z)) = proj z)
    (chart : ∀ u : Over.mk (fieldSpecMap K ℂ) ⟶ U,
      sec (Additive.ofMul (u ≫ incl)) = Additive.ofMul (u ≫ s))
    {t₀ : schemeTorus K Unit ⟶ Over.mk (𝟙 (Spec (.of K)))} (sq : IsPullback inc t₀ π 1)
    (zeros : ∀ z, S z = 0 ↔ proj z = 0)
    (t w : E → G) (pt : ∀ a, pC (t a) = a) (pw : ∀ a, pC (w a) = a)
    (norm : t 0 = 0)
    (param : E → ℂ) (paramEq : ∀ z, S z ≠ 0 → -2 * X z / Y z = param (proj z))
    (cont : Continuous (fun z => (proj z).toMul.left (⊥ : PrimeSpectrum ℂ)))
    (U₀ U₁ : C.variety.left.Opens)
    (hzero : (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U₀)
    (hpole : (-proj (log q)).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U₁)
    (pos : ∀ b : E, b.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U₀ → b ≠ 0 → b + proj (log q) ≠ 0 →
      ∃ l : ℂˣ, sec b = t b + chartInclusion pC κC (Additive.ofMul l) ∧ (l : ℂ) = param b)
    (neg : ∀ b : E, b.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U₁ → b ≠ 0 → b + proj (log q) ≠ 0 →
      ∃ l : ℂˣ, sec b = w b + chartInclusion pC κC (Additive.ofMul l) ∧ (l : ℂ) * param (b + proj (log q)) = 1)
    (O : ℂ → C.variety.left.Opens) (hO : ∀ x, IsAffineOpen (O x))
    (a : ∀ x, vectorOpen C (O x) ⟶ T) (ha : ∀ x, a x ≫ π = vectorOpenMap C (O x))
    (charts : ∀ x, ∃ y : ℂ → (Over.mk (fieldSpecMap K ℂ) ⟶ vectorOpen C (O x)),
      (∀ f, AnalyticAt ℂ (fun z => ev (y z) f) x) ∧
      ∀ᶠ z in 𝓝 x, y z ≫ vectorOpenMap C (O x) = (proj z).toMul ∧
        (if proj x = 0 then t (proj z) else if proj x = -proj (log q) then w (proj z)
          else sec (proj z)) = Additive.ofMul (y z ≫ a x)) :
    ∃ (sT : H → V) (hsT : ∀ a, p (sT a) = a)
      (hμ : ∀ a b, κ ⟨sT a + sT b - sT (a+b), by
        change p _ = 0; rw [map_sub,map_add,hsT,hsT,hsT,sub_self]⟩ = D.μ (φ a) (φ b) q),
      ∀ b, b ≠ 0 → b ≠ -mark →
        ∃ u : Over.mk (fieldSpecMap K F) ⟶ U, u ≫ incl = b.toMul ∧ u ≫ s = (sT b).toMul := by
  have avoid := markedRawAvoid_bad q φ ({0,-mark} : Set H) inj mark hm (by simp) (by simp)
  have surj := markedOpenSurj π incl s hs p hp ({0,-mark} : Set H) (by simp) cover
  obtain ⟨origin,pole,period⟩ := openOrigin h (log q) proj
    (mt (zeros _).mpr (nonzero q _ (lift q) hq)) zeros (chartInclusion pC κC) sec t w param
    (fun b : E => b.toMul.left (⊥ : PrimeSpectrum ℂ)) cont U₀ U₁ U₀.isOpen U₁.isOpen hzero hpole
    pos neg (fun z => -2 * X z / Y z) paramEq
  obtain ⟨ψ,prj,ker,good⟩ := markedThreeComparison D q φ π incl s hs p hp κ
    ({0,-mark} : Set H) (by simp) surj cover disc simple log realize h fund baseMap proj lift
    nonzero hq avoid inc hk pC κC hi base per sec pb chart sq zeros t w pt pw norm origin pole period O hO a ha charts
  obtain ⟨sT,hsT,hμ,_,unique⟩ := D.extendSection q p κ φ ψ prj ker surj
  refine ⟨sT,hsT,hμ,?_⟩
  intro b h₀ h₂
  obtain ⟨u,hu,hv⟩ := good b (by simp [h₀,h₂])
  have eq : p (Additive.ofMul (u ≫ s)) = b := by
    apply Additive.toMul.injective
    rw [hp]
    change (u ≫ s) ≫ π = b.toMul
    rw [Category.assoc,hs,hu]
  exact ⟨u,hu,congrArg Additive.toMul (unique b _ eq hv).symm⟩

#print axioms markedThreeFull
end Q484.HeightFull
