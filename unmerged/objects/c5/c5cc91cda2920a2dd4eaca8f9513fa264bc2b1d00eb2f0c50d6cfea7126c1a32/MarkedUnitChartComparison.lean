import Q484.HeightFull.MarkedUnitRawChord
import Q484.HeightFull.MarkedUnitChartFixed
import Q484.HeightFull.MarkedUnitOpenKernel
import Q484.HeightFull.MarkedUnitGoodDense
import Q484.HeightFull.MarkedUnitRawAvoid
import Q484.HeightFull.MarkedUnitChordComparison
import Q484.HeightFull.MarkedUnitOpenComparison
import Q484.HeightFull.SigmaChordFormula
import Q484.HeightFull.MarkedUnitSchemeCoverBridge
import Q484.HeightFull.MarkedUnitOpenHomExtend
import Q484.HeightFull.MarkedUnitOpenLiftLaw
import Q484.HeightFull.MarkedUnitOpenSectionLaw
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1800000
variable {K F : Type} [Field K] [Field F]
    {B T U : Over (Spec (CommRingCat.of K))} [GrpObj B] [GrpObj T]
    [IsCommMonObj B] [IsCommMonObj T]
    {f : Spec (.of F) ⟶ Spec (.of K)}
local notation "H" => schemePoints B (Over.mk f)
local notation "V" => schemePoints T (Over.mk f)

open Q484.Height Q484.Height.MarkedUnit Filter Topology
theorem markedChartComparison [Algebra F ℂ] [Infinite H] {A : Type} [AddCommGroup A]
    (D : SigmaExtension A F) (q : A) (φ : H →+ A) (π : T ⟶ B) (incl : U ⟶ B) [IsOpenImmersion incl.left]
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
    {E G : Type} [AddCommGroup E] [AddCommGroup G]
    (baseMap : A →+ E) (proj : ℂ →+ E) (lift : ∀ a, proj (log a) = baseMap a)
    (nonzero : ∀ a z, proj z = baseMap a → a ≠ 0 → S z ≠ 0)
    (hq : q ≠ 0) (avoid : ∀ a, a ∉ bad → φ a ≠ 0 ∧ φ a ≠ -q)
    (i : Additive ℂˣ →+ G) (inj : Function.Injective i)
    (j : V →+ G) (kernel : ∀ m, j (κ.symm m).val =
      i (Additive.ofMul (Units.map (algebraMap F ℂ).toMonoidHom m.toMul)))
    (sec : E → G) (per : ∀ a, proj (lattice a) = 0)
    (sectionEq : ∀ a, a ∉ bad → ∀ u : Over.mk f ⟶ U, u ≫ incl = a.toMul →
      j (Additive.ofMul (u ≫ s)) = sec (baseMap (φ a)))
    (pC : G →+ E) (ker : ∀ a, pC a = 0 → ∃ c, i c = a)
    (pb : ∀ z, pC (sec (proj z)) = proj z)
    (readC : G → ℂ) (read : ∀ m : ℂˣ, readC (i (Additive.ofMul m)) = m)
    (r : ℂ → ℂ → G) (pr : ∀ x z, pC (r x z) = proj z)
    (zero : r 0 0 = 0) (atv : ∀ a, a ∉ bad → r (log (φ a)) (log (φ a)) = sec (baseMap (φ a)))
    (smooth : ∀ a, a ∉ bad → ∀ x, AnalyticAt ℂ (fun z =>
      readC (r x z + sec (baseMap (φ a)) - r (x+log (φ a)) (z+log (φ a)))) x)
    (unit : ℂ → ℂ → ℂ) (an : ∀ x, AnalyticAt ℂ (unit x) x) (un : ∀ x, unit x x ≠ 0)
    (axis : unit 0 0 = S (log q))
    (change : ∀ x, ∀ᶠ z in 𝓝 x, S z ≠ 0 → S (z+log q) ≠ 0 →
      ∃ l : ℂˣ, sec (proj z) = r x z + i (Additive.ofMul l) ∧
        (l : ℂ) * S (z+log q) = unit x z * S z) :
    ∃ ψ : V →+ D.Point q, (∀ y, (ψ y).base = φ (p y)) ∧
      (∀ x : p.ker, ψ x.val = ⟨0,κ x⟩) ∧
      ∀ a ∉ bad, ∃ u : Over.mk f ⟶ U, u ≫ incl = a.toMul ∧
        ψ (Additive.ofMul (u ≫ s)) = D.zeroSection q (φ a) := by
  obtain ⟨nz,nq,sum⟩ := markedRawAvoid q φ bad baseMap proj log lift nonzero hq avoid
  apply markedChordComparison D q φ π incl s hs p hp κ bad finite surj cover disc simple log realize nz nq sum
  intro a b ha hb hab u v w hu hv hw
  let m := markedOpenValue π incl s hs p hp κ hu hv hw
  have e := markedOpenValue_spec π incl s hs p hp κ hu hv hw
  refine ⟨m,e,?_⟩

  have hn : sigmaRawNum S (log (φ a)) (log (φ b)) (log q) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (nz a ha).1 (nz b hb).1) nq) (sum a b hab).2
  have hd : sigmaRawDen S (log (φ a)) (log (φ b)) (log q) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (nz a ha).2 (nz b hb).2) (sum a b hab).1
  have eq := congrArg j e
  rw [map_sub,map_add,sectionEq a ha u hu,sectionEq b hb v hv,
    sectionEq (a+b) hab w hw,kernel,map_add φ,map_add baseMap] at eq
  have rigid := chartRigidFixed h fund i inj pC ker proj (fun z => sec (proj z)) pb
    (log (φ b)) (log q) (nz b hb).1 nq (nz b hb).2
    (by intro z k; simp only [map_add,per,add_zero]) readC read r pr zero
    (by rw [lift]; exact atv b hb) (by simpa only [lift] using smooth b hb)
    unit an un axis change _ hn hd
  simp only [map_add,lift] at rigid
  rw [eq,read] at rigid
  have same : algebraMap F ℂ (m.toMul : F) = _ := rigid
  rw [same]
  exact rawChord disc simple _ _ _ (nz a ha).1 (nz b hb).1 nq (sum a b hab).1
    (nz b hb).2 (nz a ha).2 (sum a b hab).2 _ _ hd (mul_comm _ _)

#print axioms markedChartComparison
end Q484.HeightFull


