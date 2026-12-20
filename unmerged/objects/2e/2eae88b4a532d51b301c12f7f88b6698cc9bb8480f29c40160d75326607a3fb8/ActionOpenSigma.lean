import Q484.HeightFull.ActionGenericSigma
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
theorem action_open_sigma_data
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
    (U : PairIndex I → Over (Spec (.of K))) (openIncl : ∀ j, U j ⟶ B) [∀ j, Mono (openIncl j)]
    (localSection : ∀ j, U j ⟶ S j) (section_eq : ∀ j, localSection j ≫ f j = openIncl j)
    (cover : ∀ j a, a ∉ bad j → ∃ u : Over.mk (fieldSpecMap K L) ⟶ U j,
      identify (Additive.ofMul (u ≫ openIncl j)) = a)
    (generic : ∀ j a c, a ∉ bad j → c ∉ bad j → a+c ∉ bad j →
      ∀ u v w : Over.mk (fieldSpecMap K L) ⟶ U j,
        identify (Additive.ofMul (u ≫ openIncl j)) = a →
        identify (Additive.ofMul (v ≫ openIncl j)) = c →
        identify (Additive.ofMul (w ≫ openIncl j)) = a+c →
      ∃ m : Additive Lˣ, algebraMap L ℂ (m.toMul : L) =
        sigmaMultiply sigma (log a) (log c) (log (weierstrassBasePoint W L (P j.val.2))) ∧
        (Additive.ofMul (u ≫ localSection j) : fieldRows (S j) L) + Additive.ofMul (v ≫ localSection j) =
          Additive.ofMul (w ≫ localSection j) + Additive.ofMul (unitPoint K L Unit (fun _ => m) ≫ incl j))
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
  let witness := fun j => SigmaExtension.line_scheme_section (f j) (openIncl j) (localSection j)
    (section_eq j) identify (bad j) (cover j)
  let sec := fun j => Classical.choose (witness j)
  let spec := fun j => Classical.choose_spec (witness j)
  refine action_generic_sigma_data W exp Λ hexp hinj exactness B f identify hb₀ P incl sections
    kernel₁ mul quasi sigma hs h₁ h₂ h₃ A X Y ζ d aff zeroes log law bad fin sec
    (fun j => (spec j).1) ?_ ?_ oriented
  · intro l σ j a ha hb
    apply (spec j).2.1 σ.val a (σ • a) ha hb
    apply identify.injective
    change identify (σ • identify.symm a) = identify (identify.symm (σ • a))
    rw [hb₀ l σ,identify.apply_symm_apply,identify.apply_symm_apply]
  · intro j a c ha hc hac
    have lift (x : El) (hx : x ∉ bad j) : ∃ u : Over.mk (fieldSpecMap K L) ⟶ U j,
        identify (Additive.ofMul (u ≫ openIncl j)) = x ∧
        sec j x = Additive.ofMul (u ≫ localSection j) := by
      obtain ⟨u,hu⟩ := (spec j).2.2 x hx
      refine ⟨u,?_,Additive.toMul.injective hu⟩
      have h := (spec j).1 x hx
      change identify (Additive.ofMul ((sec j x).toMul ≫ f j)) = x at h
      change (sec j x).toMul = _ at hu
      rw [hu, Category.assoc, section_eq] at h
      exact h
    obtain ⟨u,hu,eu⟩ := lift a ha
    obtain ⟨v,hv,ev⟩ := lift c hc
    obtain ⟨w,hw,ew⟩ := lift (a+c) hac
    rw [eu,ev,ew]
    exact generic j a c ha hc hac u v w hu hv hw

#print axioms action_open_sigma_data
end Q484.Height
