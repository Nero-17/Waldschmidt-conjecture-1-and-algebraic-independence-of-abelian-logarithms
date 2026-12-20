import Q484.HeightFull.SigmaInfinite
import Q484.HeightFull.SigmaExtensionDescent
import Q484.HeightFull.SigmaLineComplex
import Q484.HeightFull.SigmaScale
import Q484.HeightFull.OpenImage
import Q484.HeightFull.GoodOpenScale
import Q484.HeightFull.SigmaExtensionSection
import Q484.HeightFull.SigmaCurve
import Q484.HeightFull.SigmaExtensionIso
open Q484.HeightGrid
open NumberField IsLocalRing
open CategoryTheory.Limits
open Filter Q484.Criterion
open scoped Classical
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Height.IntegralTorus Q484.Main Q484.Signed Q484.Scales Q484.Division IntermediateField
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry

attribute [local instance] weierstrassKernelAction weierstrassKernelUnits cartierFact
variable {I K L : Type} [LinearOrder I] [Fintype I]
  [Field K] [NumberField K] [DecidableEq K] [Field L] [CharZero L] [Algebra K L] 
   [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L]
  (W : WeierstrassCurve.Affine K) [W.IsElliptic]
  (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ)) (Λ : ℤ × ℤ →+ ℂ)
  (hexp : Function.Surjective exp) (hinj : Function.Injective Λ)
  (exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v)
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  (G B : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]

local notation "El" => Point (W.baseChange L)
def actionBasisJ : Matrix (Fin 2) (Fin 2) ℤ := !![0,-1;1,0]
theorem actionBasisJ_skew : ∀ i j, actionBasisJ i j = -actionBasisJ j i := by intro i j; fin_cases i <;> fin_cases j <;> norm_num [actionBasisJ]
theorem actionBasisJ_unit : IsUnit actionBasisJ.det := by norm_num [actionBasisJ,Matrix.det_fin_two]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
include hexp hinj exactness in
theorem action_sigma_data
    {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ B)
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)]
    (identify : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ (Point (W.baseChange L)))
    (hb₀ : ∀ l : Nat.Primes, ∀ (g : weierstrassKernel W L l.val) y, identify (g • y) = g • identify y)
    (P : I → W.Point)
    (incl : ∀ j, schemeTorus K Unit ⟶ S j)
    (sections : ∀ j, ∀ y : B.left, ∃ U : B.left.Opens, y ∈ U ∧
      ∃ s : U.toScheme ⟶ (S j).left, s ≫ (f j).left = U.ι)
    (kernel₁ : ∀ j, IsPullback (incl j) (lineBase _) (f j) 1)
    (mul : ∀ j (a b : Additive Lˣ), unitPoint K L Unit (fun _ => a+b) ≫ incl j =
      (unitPoint K L Unit (fun _ => a) ≫ incl j) * (unitPoint K L Unit (fun _ => b) ≫ incl j))
    (quasi : ℤ × ℤ →+ ℂ)
    (sigma : ℂ → ℂ) (hs : SigmaPeriods sigma Λ quasi)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (A X Y ζ : ℂ → ℂ) (d : SlopeDisc sigma A X Y ζ ⊤)
    (aff : ∀ t, sigma t ≠ 0 → ∃ he, exp t = Point.some (X t) (Y t/2) he)
    (zeroes : ∀ z, sigma z = 0 ↔ exp z = 0)
    (log : Point (W.baseChange L) → ℂ)
    (law : ∀ a, exp (log a) = complexPointEmbedding W L a)
    (frame : ∀ j, fieldRows (S j) L → ℂ)
    (axis : ∀ j (m : Additive Lˣ), frame j (Additive.ofMul (unitPoint K L Unit (fun _ => m) ≫ incl j)) =
      algebraMap L ℂ (m.toMul : L))
    (product : ∀ j y z, frame j (y+z) = frame j y * frame j z *
      sigmaMultiply sigma (log (identify (mapFieldPoints (f j) y)))
        (log (identify (mapFieldPoints (f j) z))) (log (weierstrassBasePoint W L (P j.val.2))))
    (bad : ∀ _ : PairIndex I, Set (Point (W.baseChange L))) (fin : ∀ j, (bad j).Finite)
    (s : ∀ j, Point (W.baseChange L) → fieldRows (S j) L)
    (section₁ : ∀ j a, a ∉ bad j → identify (mapFieldPoints (f j) (s j a)) = a)
    (natural : ∀ (l : Nat.Primes) (σ : weierstrassKernel W L l.val) j a,
      a ∉ bad j → σ • a ∉ bad j → σ • s j a = s j (σ • a))
    (formula : ∀ j a, a ∉ bad j → frame j (s j a) = 1)
    (oriented : Λ (1,0) * quasi (0,1) - Λ (0,1) * quasi (1,0) =
      2 * Real.pi * Complex.I) :
    ∃ (D : PointBiextension El L)
    (rigid : ∀ h z, D.trivial (D.sum 0 0 0 h z) =
      D.trivial z.val.1 + D.trivial z.val.2)
    (iso : ∀ j : PairIndex I, D.H (weierstrassBasePoint W L (P j.val.2)) ≃+ fieldRows (S j) L)
    (fi : ∀ j m, (iso j (D.j _ m)).toMul = unitPoint K L Unit (fun _ => m) ≫ incl j)
    (fp : ∀ j y, identify (mapFieldPoints (f j) (iso j y)) = D.π _ y)
    (ρ : ∀ l : Nat.Primes, D.Transport (weierstrassKernel W L l.val))
    (nat : ∀ (l : Nat.Primes) (g : weierstrassKernel W L l.val) (j : PairIndex I)
      (q : PullIndex l.val (weierstrassBasePoint W L (P j.val.2))) (y : D.H q.val),
      iso j (D.power l.val _ _ (pullIndexTranslate l.val _
        (weierstrassKernel_base W L l.val (P j.val.2)) g q).property ((ρ l).act g _ y)) =
      g • iso j (D.power l.val _ _ q.property y))
    (V : D.Coordinates (complexPointEmbedding W L) exp Λ quasi),
      quasi (1,0) * Λ (0,1) - quasi (0,1) * Λ (1,0) =
        2 * Real.pi * Complex.I * actionBasisJ 0 1 := by
  let hE := sigma_weierstrass W h₁ h₂ h₃ hs d exp aff exactness zeroes log law
  let E := Classical.choose hE
  let val := (Classical.choose_spec hE).1
  let eqv : ∀ (l : Nat.Primes) (g : weierstrassKernel W L l.val) a b c,
      E.μ (g • a) (g • b) (g • c) = g • E.μ a b c := by
    intro l g a b c
    apply Additive.toMul.injective
    apply Units.ext
    exact (Classical.choose_spec hE).2 g.val a b c
  let pts := fun j => single_kernel_fields W identify (f j) (sections j) (incl j) _ (kernel₁ j) (mul j)
  let inc := fun j => Classical.choose (pts j)
  let iSpec := fun j => Classical.choose_spec (pts j)
  let π := fun j => identify.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
  let base := fun j : PairIndex I => weierstrassBasePoint W L (P j.val.2)
  let ker : ∀ j, (π j).ker = (inc j).range := by
    intro j
    ext y
    exact (iSpec j).2.2.2.1 y

  letI : Infinite (Point (W.baseChange L)) :=
    infinite_of_torsion_count (torsionCountOfPeriods W exp Λ hexp hinj exactness)
  let coeff : ∀ j, ∃ r : fieldRows (S j) L → Additive Lˣ,
      (∀ m, r (inc j m) = m) ∧
      (∀ y z, r (y+z) = r y + r z + E.μ (π j y) (π j z) (base j)) ∧
      (∀ a, a ∉ bad j → r (s j a) = 0) := by
    intro j
    let rC := frame j
    have hu : ∀ m, rC (inc j m) = algebraMap L ℂ (m.toMul : L) := by
      intro m
      rw [show inc j m = _ from congrArg Additive.ofMul ((iSpec j).1 m)]
      exact axis j m
    have one := formula j
    obtain ⟨r,hr,hu',hm'⟩ := E.line_descent (base j) (inc j) (π j) (ker j) rC hu
      (fun y z => by rw [val]; exact product j y z) (bad j) (fin j)
      (fun a ha => ⟨s j a,section₁ j a ha,one a ha⟩)
    refine ⟨r,hu',hm',fun a ha => ?_⟩
    apply SigmaExtension.unitComplex_injective
    exact ((hr _).trans (one a ha)).trans (map_one (algebraMap L ℂ)).symm
  let r := fun j => Classical.choose (coeff j)
  let norm := fun j => (Classical.choose_spec (coeff j)).1
  let addR := fun j => (Classical.choose_spec (coeff j)).2.1
  let onS : ∀ j a, a ∉ bad j → r j (s j a) = 0 := fun j => (Classical.choose_spec (coeff j)).2.2
  let compat : ∀ (l : Nat.Primes) (σ : weierstrassKernel W L l.val) j y,
      r j (σ • y) = σ • r j y := by
    intro l σ j y
    have hp' : ∀ x, π j (σ • x) = σ • π j x := by
      intro x
      change identify (mapFieldPoints (f j) (σ • x)) = _
      rw [show mapFieldPoints (f j) (σ • x) = σ • mapFieldPoints (f j) x from
        mapFieldPoints_smul (f j) σ.val x, hb₀ l σ]
      rfl
    have fixed : σ • base j = base j := weierstrassKernel_base W L l.val (P j.val.2) σ
    have finite := (fin j).union ((fin j).preimage (MulAction.injective σ).injOn)
    refine E.line_equivariant (base j) (inc j) (π j) (r j) (ker j) (norm j) (addR j)
      σ (fun m => ((iSpec j).2.2.2.2 l σ m).symm) hp'
      (fun a c => by simpa only [fixed] using eqv l σ a c (base j)) _ finite ?_ y
    intro a ha
    have h : a ∉ bad j := fun h => ha (Or.inl h)
    have h' : σ • a ∉ bad j := fun h => ha (Or.inr h)
    refine ⟨s j a, section₁ j a h, ?_⟩
    change r j (σ • s j a) = σ • r j (s j a)
    rw [natural l σ j a h h', onS j _ h', onS j _ h,smul_zero]
  let onto := fun j => (iSpec j).2.1
  let iso := fun j => E.iso (base j) (inc j) (π j) (r j) (onto j) (ker j) (norm j) (addR j)
  refine ⟨E.model,
    (by
      intro h z
      let x : E.Point 0 := z.val.1
      let y : E.Point 0 := z.val.2
      change x.value + y.value + E.μ 0 0 x.base = x.value + y.value
      rw [E.zero,add_zero]),
    iso, (by
      intro j m
      exact (congrArg Additive.toMul (E.iso_unit (base j) (inc j) (π j) (r j)
        (onto j) (ker j) (norm j) (addR j) m)).trans ((iSpec j).1 m)),
    (fun j => E.iso_project (base j) (inc j) (π j) (r j) (onto j) (ker j) (norm j) (addR j)),
    (fun l => E.transport _ (eqv l)),
    (by
      intro l tau j q y
      exact E.iso_nat (base j) (inc j) (π j) (r j) (onto j) (ker j) (norm j) (addR j)
        _ (eqv l) (by
          intro σ x
          change identify (mapFieldPoints (f j) (σ • x)) = _
          rw [show mapFieldPoints (f j) (σ • x) = σ • mapFieldPoints (f j) x from
            mapFieldPoints_smul (f j) σ.val x, hb₀ l σ]
          rfl) (fun σ => compat l σ j) l.val tau q.val q.property
        (pullIndexTranslate l.val _ (weierstrassKernel_base W L l.val (P j.val.2)) tau q).property y),
    E.coordinates _ _ _ log law val hs exactness, ?_⟩
  change _ = _ * ((-1 : ℤ) : ℂ)
  rw [← oriented]
  push_cast
  ring

#print axioms action_sigma_data
end Q484.Height

