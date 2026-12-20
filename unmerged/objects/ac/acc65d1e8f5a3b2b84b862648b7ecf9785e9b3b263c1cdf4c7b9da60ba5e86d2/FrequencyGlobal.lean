import Q484.HeightFull.PrescribedGlobal
import Q484.HeightFull.SigmaInfinite
import Q484.HeightFull.SigmaExtensionDescent
import Q484.HeightFull.SigmaLineComplex
import Q484.HeightFull.SigmaScale
import Q484.HeightFull.OpenImage
import Q484.HeightFull.FrequencyModel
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

private def frequencyBasisJ : Matrix (Fin 2) (Fin 2) ℤ := !![0,-1;1,0]
private theorem frequencyBasisJ_skew : ∀ i j, frequencyBasisJ i j = -frequencyBasisJ j i := by intro i j; fin_cases i <;> fin_cases j <;> norm_num [frequencyBasisJ]
private theorem frequencyBasisJ_unit : IsUnit frequencyBasisJ.det := by norm_num [frequencyBasisJ,Matrix.det_fin_two]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
noncomputable def frequency_global_scale
    {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ B)
    (arrow : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback arrow v (fibreBaseArrow I B) (fibreTupleArrow f))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (arrow ≫ Pi.π (fun _ : I => B) k)]
    [∀ j, IsMonHom (v ≫ Pi.π S j)]
    (identify : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ (Point (W.baseChange L)))
    (hb₀ : ∀ l : Nat.Primes, ∀ (g : weierstrassKernel W L l.val) y, identify (g • y) = g • identify y)
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (n : ℤ) (nonzero : n ≠ 0)
    (P : I → W.Point)
    (incl : ∀ j, schemeTorus K Unit ⟶ S j)
    (sections : ∀ j, ∀ y : B.left, ∃ U : B.left.Opens, y ∈ U ∧
      ∃ s : U.toScheme ⟶ (S j).left, s ≫ (f j).left = U.ι)
    (kernel₁ : ∀ j, IsPullback (incl j) (lineBase _) (f j) 1)
    (mul : ∀ j (a b : Additive Lˣ), unitPoint K L Unit (fun _ => a+b) ≫ incl j =
      (unitPoint K L Unit (fun _ => a) ≫ incl j) * (unitPoint K L Unit (fun _ => b) ≫ incl j))
    (proj : ((fun k => identify (mapFieldPoints (arrow ≫ Pi.π (fun _ : I => B) k)
      (restrictPoints G (fieldPointArrow K L) R)))) =
      fun j => weierstrassBasePoint W L (P j))
    (q₀ : Nat.Primes → ℕ → I → Point (W.baseChange L))
    (start₀ : ∀ l i, l.val • q₀ l 0 i = weierstrassBasePoint W L (P i))
    (step₀ : ∀ l m i, l.val • q₀ l (m+1) i = q₀ l m i)
    (index₀ : 0 < (adelicKummerMap W L P q₀ start₀ step₀).range.index)

    (quasi : ℤ × ℤ →+ ℂ)
    (sigma : ℂ → ℂ) (periods : SigmaPeriods sigma Λ quasi)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (A Xcoord Ycoord ζ : ℂ → ℂ) (d : SlopeDisc sigma A Xcoord Ycoord ζ ⊤)
    (aff : ∀ t, sigma t ≠ 0 → ∃ he, exp t = Point.some (Xcoord t) (Ycoord t/2) he)
    (zeroes : ∀ z, sigma z = 0 ↔ exp z = 0)
    (log : Point (W.baseChange L) → ℂ)
    (law : ∀ a, exp (log a) = complexPointEmbedding W L a)
    (lift : ∀ j, fieldRows (S j) L → ℂ → ℂ → ℂ → Prop)
    (lifts : ∀ j y, ∃ z t w, lift j y z t w)
    (add : ∀ j y z t w y' z' t' w', lift j y z t w → lift j y' z' t' w' →
      lift j (y+y') (z+z') (t+t') (w+w'))
    (point : ∀ j y z t w, lift j y z t w →
      exp z = complexPointEmbedding W L (identify (mapFieldPoints (f j) y)))

    (sub : ∀ j y z t w y' z' t' w', lift j y z t w → lift j y' z' t' w' →
      lift j (y-y') (z-z') (t-t') (w-w'))
    (period : ∀ j z t w, lift j 0 z t w → ∃ (a : ℤ × ℤ) (m : ℤ),
      z = Λ a ∧ t = quasi a ∧ w = m * (2 * Real.pi * Complex.I))
    (torus : ∀ j (m : Additive Lˣ),
      lift j (Additive.ofMul (unitPoint K L Unit (fun _ => m) ≫ incl j))
        0 0 (Complex.log (algebraMap L ℂ (m.toMul : L))))
    (bad : ∀ _ : PairIndex I, Set (Point (W.baseChange L))) (fin : ∀ j, (bad j).Finite)
    (U : PairIndex I → Over (Spec (.of K))) (openIncl : ∀ j, U j ⟶ B) [∀ j, Mono (openIncl j)]
    (localSection : ∀ j, U j ⟶ S j) (section_eq : ∀ j, localSection j ≫ f j = openIncl j)
    (cover : ∀ j a, a ∉ bad j → ∃ u : Over.mk (fieldSpecMap K L) ⟶ U j,
      identify (Additive.ofMul (u ≫ openIncl j)) = a)
    (formula : ∀ j (u : Over.mk (fieldSpecMap K L) ⟶ U j), ∃ z t w,
      lift j (Additive.ofMul (u ≫ localSection j)) z t w ∧
      Complex.exp (w - t * log (weierstrassBasePoint W L (P j.val.2))) =
      sigmaInverse sigma z (log (weierstrassBasePoint W L (P j.val.2))))
    (oriented : Λ (1,0) * quasi (0,1) - Λ (0,1) * quasi (1,0) =
      2 * Real.pi * Complex.I) 
    (r₀ : ℕ) (w : Col I (PairIndex I) → ℂ)
    (hw₀ : w .scalar ≠ 0) {b : ℕ} (hb : 0 < b) {j : ℕ → ℕ}
    (stop : ∀ᶠ t in atTop, let d := Fintype.card (MarkWord I (PairIndex I) (2*r₀))
      markStopped r₀ d w (cutoff b t) (level b d t) (j t))
    [Algebra.IsAlgebraic K L] [IsGalois K L]
    [LocallyOfFiniteType G.hom] [LocallyOfFiniteType B.hom]
    (ground : IntermediateField K L) [FiniteDimensional K ground]
    [GrpObj (∏ᶜ fun _ : I => B)] [∀ s, IsMonHom (Pi.π (fun _ : I => B) s)]
    (c : schemeTorus K (PairIndex I) ⟶ G)
    (kernel : c ≫ arrow = lineBase _ ≫ 1)
    (hc : ∀ j, c ≫ v ≫ Pi.π S j = torusProjection K (PairIndex I) j ≫ incl j)
    {RModel : Type} [CommRing RModel]
    (s : 𝓞 K) (hs : s ≠ 0) [Algebra (𝓞 K) RModel] [IsLocalization.Away s RModel]
    [Mono (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) RModel)))]
    [LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) RModel)))]
    {X Y Z : Over (Spec (.of RModel))} [GrpObj X] [IsCommMonObj X]
    [GrpObj Y] [IsCommMonObj Y] [GrpObj Z] [IsCommMonObj Z] [IsSeparated Y.hom] [IsSeparated X.hom]
    (π : X ⟶ Z) [IsMonHom π] (pr : I → (Z ⟶ Y)) [∀ s, IsMonHom (pr s)]
    (fan : IsLimit (Fan.mk (f := fun _ : I => Y) Z pr))
    (EModel MModel : (PairIndex I) → Over Z.left) (zero : ∀ j, Z.left ⟶ (EModel j).left)
    (hz : ∀ j, zero j ≫ (EModel j).hom = 𝟙 Z.left)
    (i : ∀ j, MModel j ⟶ EModel j) [∀ j, IsOpenImmersion (i j).left]
    (complement : ∀ j, Set.range (i j).left = (Set.range (zero j))ᶜ)
    (lp : ∀ j, Over.mk π.left ⟶ MModel j)
    (lf : IsLimit (Fan.mk (f := MModel) (Over.mk π.left) lp))
    (charts : ∀ j, ∀ y : Z.left, ∃ U : Z.left.Opens, y ∈ U ∧ LineChart (EModel j) (zero j) U)
    (incR : schemeTorus RModel (PairIndex I) ⟶ X) (t : schemeTorus RModel (PairIndex I) ⟶ Over.mk (𝟙 (Spec (.of RModel))))
    (kerSq : IsPullback incR t π 1)
    [LocallyOfFiniteType X.hom]
    (g : G.left ⟶ X.left)
    (hg : g ≫ X.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) RModel)) =
      G.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))
    (finite : ∀ N : ℕ, N ≠ 0 → IsFinite (modelMultiply Y N).left)
    (etale : ∀ N : ℕ, N ≠ 0 →
      Etale (modelMultiply ((Over.pullback (invertMultiply RModel N)).obj Y) N).left)
    (compare : ∀ (H : IntermediateField K L) (O : Type) [CommRing O] [IsDomain O]
      [Algebra O H] [IsFractionRing O H] (b : RModel →+* O),
      (∀ x : 𝓞 K, algebraMap O H (b (algebraMap (𝓞 K) RModel x)) = algebraMap K H x) →
      let f := Spec.map (CommRingCat.ofHom b)
      let F := Over.pullback f
      letI := b.toAlgebra
      let tH := Spec.map (CommRingCat.ofHom (algebraMap O H))
      let inc := torusLift RModel O (PairIndex I) ≫ F.map incR
      ∃ (e : (Over.pullback (fieldSpecMap K H)).obj G ≅ (Over.pullback tH).obj (F.obj X))
        (d : (Over.pullback (fieldSpecMap K H)).obj B ≅ (Over.pullback tH).obj (F.obj Y)),
        IsMonHom e.hom ∧ IsMonHom d.hom ∧
        e.hom.left ≫ pullback.fst (F.obj X).hom tH ≫ pullback.fst X.hom f =
          pullback.fst G.hom (fieldSpecMap K H) ≫ g ∧
        (∀ j : I, (Over.pullback (fieldSpecMap K H)).map (arrow ≫ Pi.π (fun _ : I => B) j) ≫ d.hom =
          e.hom ≫ (Over.pullback tH).map (F.map π ≫ F.map (pr j))) ∧
        torusLift K H (PairIndex I) ≫ (Over.pullback (fieldSpecMap K H)).map c ≫ e.hom =
          torusLift O H (PairIndex I) ≫ (Over.pullback tH).map inc)
    {k₁ : ℕ} (hk : 2 ≤ k₁) (p : ℕ) (hp : p.Prime) (a : ℝ) (haPos : 0 < a)
    (ha₀ : 1 / (b : ℝ) ≤ a) :=
  let witness := fun j => SigmaExtension.line_scheme_section (f j) (openIncl j) (localSection j)
    (section_eq j) identify (bad j) (cover j)
  let sec := fun j => Classical.choose (witness j)
  let spec := fun j => Classical.choose_spec (witness j)
  let hi := markedDivisionTower_open_of_index W L P q₀ start₀ step₀ index₀
    (divisionOfPeriods W exp Λ hexp hinj exactness)
  let hf := open_sigma_frames W exp Λ hexp hinj exactness B f identify hb₀ P
    incl sections kernel₁ mul quasi sigma periods h₁ h₂ h₃ A Xcoord Ycoord ζ d
    aff zeroes log law lift lifts add point sub period torus bad fin sec (fun j => (spec j).1)
    (by
      intro l σ j a ha hb
      apply (spec j).2.1 σ.val a (σ • a) ha hb
      apply identify.injective
      change identify (σ • identify.symm a) = identify (identify.symm (σ • a))
      rw [hb₀ l σ,identify.apply_symm_apply,identify.apply_symm_apply])
    (by
      intro j a ha
      obtain ⟨u,hu⟩ := (spec j).2.2 a ha
      have he : sec j a = Additive.ofMul (u ≫ localSection j) := Additive.toMul.injective hu
      rw [he]
      exact formula j u)
    oriented
  frequency_poincare_model W exp Λ hexp hinj exactness G B
    f arrow v sq identify hb₀ R n nonzero frequencyBasisJ frequencyBasisJ_skew frequencyBasisJ_unit P
    incl sections kernel₁ mul proj hi hf r₀ w hw₀ hb stop ground c kernel hc s hs
    π pr fan EModel MModel zero hz i complement lp lf charts incR t kerSq g hg finite etale compare
    hk p hp a haPos ha₀

#print axioms frequency_global_scale
end Q484.Height
