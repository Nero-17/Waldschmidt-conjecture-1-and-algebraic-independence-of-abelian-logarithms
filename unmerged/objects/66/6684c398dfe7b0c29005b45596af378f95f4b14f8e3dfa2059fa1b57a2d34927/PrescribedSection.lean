import Q484.HeightFull.PrescribedOpen
import Q484.HeightFull.SigmaExtensionSection
open Q484.HeightGrid
open NumberField IsLocalRing
open CategoryTheory.Limits
open Filter Q484.Criterion
open scoped Classical
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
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

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
noncomputable def prescribed_section_scale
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
    (sigma : ℂ → ℂ) (hs : SigmaPeriods sigma Λ quasi)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (A X Y ζ : ℂ → ℂ) (d : SlopeDisc sigma A X Y ζ ⊤)
    (aff : ∀ t, sigma t ≠ 0 → ∃ he, exp t = Point.some (X t) (Y t/2) he)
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
    (U : PairIndex I → Over (Spec (.of K))) (i : ∀ j, U j ⟶ B) [∀ j, Mono (i j)]
    (s : ∀ j, U j ⟶ S j) (section_eq : ∀ j, s j ≫ f j = i j)
    (cover : ∀ j a, a ∉ bad j → ∃ u : Over.mk (fieldSpecMap K L) ⟶ U j,
      identify (Additive.ofMul (u ≫ i j)) = a)
    (formula : ∀ j (u : Over.mk (fieldSpecMap K L) ⟶ U j), ∃ z t w,
      lift j (Additive.ofMul (u ≫ s j)) z t w ∧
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
    (X₀ : Over (Spec (.of (𝓞 K)))) [LocallyOfFiniteType X₀.hom]
    (g : G.left ⟶ X₀.left)
    (hg : g ≫ X₀.hom = G.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))
    (c : schemeTorus K (PairIndex I) ⟶ G)
    (kernel : c ≫ arrow = lineBase _ ≫ 1)
    (hc : ∀ j, c ≫ v ≫ Pi.π S j = torusProjection K (PairIndex I) j ≫ incl j)
    (T : Finset ℕ)
    (models : ∀ l : ℕ, l.Prime → l ∉ T → ∀ N : ℕ, ¬ l ∣ N →
      ∀ (H : IntermediateField K L) (O : Type) [CommRing O] [IsDomain O]
        [IsDiscreteValuationRing O] [HenselianLocalRing O]
        [IsAlgClosed (ResidueField O)] [CharP (ResidueField O) l]
        [Algebra O H] [IsFractionRing O H] (base : 𝓞 K →+* O),
        (∀ x : 𝓞 K, algebraMap O H (base x) = algebraMap K H (x : K)) →
        LineModel G B X₀ g (fun s => arrow ≫ Pi.π (fun _ : I => B) s) c N H base) 
    {k₁ width : ℕ} (hk : 2 ≤ k₁) (hw : 0 < width)
    {C₀ E₀ T₀ E₁ : ℝ} (hC₀ : 1 ≤ C₀)
    (hT₀ : C₀+1 < T₀) (hE₀ : C₀ ≤ E₀) (hE₁ : 2 ≤ E₁)
    (size : ℕ) (p : ℕ) (hp : p.Prime) (a : ℝ) (haPos : 0 < a)
    (ha₀ : 1 / (b : ℝ) ≤ a) :=

  let witness := fun j => SigmaExtension.line_scheme_section (f j) (i j) (s j)
    (section_eq j) identify (bad j) (cover j)
  let t := fun j => Classical.choose (witness j)
  let spec := fun j => Classical.choose_spec (witness j)
  prescribed_open_scale W exp Λ hexp hinj exactness G B f arrow v sq identify hb₀ R n nonzero P
    incl sections kernel₁ mul proj q₀ start₀ step₀ index₀ quasi sigma hs h₁ h₂ h₃ A X Y ζ d
    aff zeroes log law lift lifts add point sub period torus bad fin t (fun j => (spec j).1)
    (by
      intro l σ j a ha hb
      apply (spec j).2.1 σ.val a (σ • a) ha hb
      apply identify.injective
      change identify (σ • identify.symm a) = identify (identify.symm (σ • a))
      rw [hb₀ l σ,identify.apply_symm_apply,identify.apply_symm_apply])
    (by
      intro j a ha
      obtain ⟨u,hu⟩ := (spec j).2.2 a ha
      have he : t j a = Additive.ofMul (u ≫ s j) := Additive.toMul.injective hu
      rw [he]
      exact formula j u)
    oriented r₀ w hw₀ hb stop ground X₀ g hg c kernel hc T models hk hw hC₀ hT₀ hE₀ hE₁ size p hp a haPos ha₀

#print axioms prescribed_section_scale
end Q484.Height
