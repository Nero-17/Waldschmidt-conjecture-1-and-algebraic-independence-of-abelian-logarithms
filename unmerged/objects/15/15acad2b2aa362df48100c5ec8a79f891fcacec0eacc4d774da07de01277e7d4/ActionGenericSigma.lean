import Q484.HeightFull.ActionFrameSigma
import Q484.HeightFull.ActionPatch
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
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
include hexp hinj exactness in
theorem action_generic_sigma_data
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
    (bad : ∀ _ : PairIndex I, Set (Point (W.baseChange L))) (fin : ∀ j, (bad j).Finite)
    (s : ∀ j, Point (W.baseChange L) → fieldRows (S j) L)
    (section₁ : ∀ j a, a ∉ bad j → identify (mapFieldPoints (f j) (s j a)) = a)
    (natural : ∀ (l : Nat.Primes) (σ : weierstrassKernel W L l.val) j a,
      a ∉ bad j → σ • a ∉ bad j → σ • s j a = s j (σ • a))
    (generic : ∀ j a c, a ∉ bad j → c ∉ bad j → a+c ∉ bad j →
      ∃ m : Additive Lˣ, algebraMap L ℂ (m.toMul : L) =
        sigmaMultiply sigma (log a) (log c) (log (weierstrassBasePoint W L (P j.val.2))) ∧
        s j a + s j c = s j (a+c) + Additive.ofMul (unitPoint K L Unit (fun _ => m) ≫ incl j))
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
    refine E.patch_coeff (base j) (inc j) (π j) (iSpec j).2.2.1 (ker j)
      (bad j) (fin j) (s j) (section₁ j) ?_
    intro a c ha hc hac
    obtain ⟨m,hm,add⟩ := generic j a c ha hc hac
    have heq : m = E.μ a c (base j) := by
      apply SigmaExtension.unitComplex_injective
      exact hm.trans (val _ _ _).symm
    rw [← heq,show inc j m = _ from congrArg Additive.ofMul ((iSpec j).1 m)]
    exact add
  choose r norm addR onS using coeff
  refine action_sigma_data W exp Λ hexp hinj exactness B f identify hb₀ P incl sections kernel₁ mul
    quasi sigma hs h₁ h₂ h₃ A X Y ζ d aff zeroes log law
    (fun j y => algebraMap L ℂ ((r j y).toMul : L)) ?_ ?_
    bad fin s section₁ natural ?_ oriented
  · intro j m
    have h : Additive.ofMul (unitPoint K L Unit (fun _ => m) ≫ incl j) = inc j m :=
      Additive.toMul.injective ((iSpec j).1 m).symm
    exact congrArg (SigmaExtension.unitComplex (L := L)) ((congrArg (r j) h).trans (norm j m))
  · intro j y z
    rw [addR]
    change algebraMap L ℂ (((r j y).toMul : L) * ((r j z).toMul : L) *
      ((E.μ (π j y) (π j z) (base j)).toMul : L)) = _
    rw [map_mul, map_mul, val]
    rfl
  · intro j a ha
    rw [onS j a ha]
    exact map_one _

#print axioms action_generic_sigma_data
end Q484.Height

